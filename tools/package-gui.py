#!/usr/bin/env python3
"""Build one self-contained, ad hoc signed macOS GUI example."""

import argparse
import os
from pathlib import Path
import plistlib
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = {
    "counter": ("gui", "Counter"),
    "scoreboard": ("gui", "Scoreboard"),
    "forms": ("gui", "Reading Room"),
    "controls": ("gui", "Control Gallery"),
    "icons": ("gui", "Icon Gallery"),
    "swatches": ("gui", "Swatches"),
    "gallery": ("gui_carousel", "Fieldnotes"),
    "effects": ("gui_carousel", "Frost"),
    "archive": ("gui_lists", "Station Archive"),
    "player": ("gui_player", "Local Player"),
    "editor": ("gui_editor", "Margins"),
}


def run(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs).stdout


def check_qt(image, version):
    linked = re.search(r"/QtCore .*current version ([^)]+)", run("otool", "-L", image))
    if not linked or linked[1] != version:
        raise ValueError(f"{image} must link to Qt {version}")


def local_path(name, image, contents):
    bases = {"@loader_path": image.parent, "@executable_path": contents / "MacOS",
             "@rpath": contents / "Frameworks"}
    base, _, tail = name.partition("/")
    return (bases[base] / tail).resolve() if base in bases else None


def relink(image, contents):
    # Some transitive libraries retain their original install IDs or search paths.
    image = image.resolve()
    if not image.is_relative_to(contents):
        raise ValueError(f"Library outside the bundle: {image}")
    frameworks = contents / "Frameworks"
    edits = []
    if image.is_relative_to(frameworks):
        identities = run("otool", "-D", image).splitlines()[1:]
        if any(local_path(name, image, contents) != image for name in identities):
            edits.extend(["-id", f"@rpath/{image.relative_to(frameworks)}"])
    paths = set(re.findall(r"^\s+path (.+) \(offset \d+\)$", run("otool", "-l", image), re.M))
    for path in paths:
        if local_path(path, image, contents) != frameworks:
            edits.extend(["-delete_rpath", path])
    if image.parent == contents / "MacOS" and "@loader_path/../Frameworks" not in paths:
        edits.extend(["-add_rpath", "@loader_path/../Frameworks"])
    if edits:
        run("install_name_tool", *edits, image)

    for name in re.findall(r"^\s+(.+) \(compatibility version ", run("otool", "-L", image), re.M):
        if name.startswith(("/usr/lib/", "/System/Library/")):
            continue
        target = local_path(name, image, contents)
        if not target or not target.is_relative_to(contents) or not target.is_file():
            raise ValueError(f"{image.name} has an unresolved or external dependency {name}")


def bundle(app, entry, title, binary, qt):
    contents = app / "Contents"
    executable = contents / "MacOS" / app.stem
    executable.parent.mkdir(parents=True)
    shutil.copyfile(binary, executable)
    executable.chmod(0o755)
    info = dict(CFBundleName=app.stem, CFBundleDisplayName=title, CFBundleExecutable=app.stem,
                CFBundleIdentifier=f"org.somelang.examples.{entry}", CFBundlePackageType="APPL",
                CFBundleInfoDictionaryVersion="6.0", CFBundleVersion="1", NSHighResolutionCapable=True)
    (contents / "Info.plist").write_bytes(plistlib.dumps(info))

    plugins = ["platforms/libqcocoa.dylib", "imageformats/libqjpeg.dylib"]
    if entry == "player":
        plugins.append("multimedia/libdarwinmediaplugin.dylib")
    files = []
    for name in plugins:
        dest = contents / "PlugIns" / name
        dest.parent.mkdir(parents=True)
        shutil.copy(Path(qt["QT_INSTALL_PLUGINS"]) / name, dest)
        files.append(dest)
    deploy = Path(qt["QT_INSTALL_BINS"]) / "macdeployqt6"
    for image in [deploy, executable, *files]:
        check_qt(image, qt["QT_VERSION"])
    run(deploy, app, "-no-plugins", "-no-codesign", f"-libpath={qt['QT_INSTALL_LIBS']}",
        *(f"-executable={plugin}" for plugin in files))
    config = contents / "Resources/qt.conf"
    config.parent.mkdir(exist_ok=True)
    config.write_text("[Paths]\nPlugins = PlugIns\n")
    shutil.copyfile(ROOT / "packages/view/core/Unicode.LICENSE", config.parent / "Unicode.LICENSE")

    frameworks = contents / "Frameworks"
    libraries = sorted(frameworks.glob("*.dylib")) + sorted(frameworks.glob("*.framework"))
    for item in [executable, *files, *libraries]:
        relink(item / item.stem if item.is_dir() else item, contents)
    for item in [*libraries, *files, app]:
        run("codesign", "--force", "--sign", "-", "--timestamp=none", item)
    run("codesign", "--verify", "--deep", "--strict", app)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=EXAMPLES)
    parser.add_argument("--binary", type=Path, help="package this executable instead of compiling")
    parser.add_argument("-o", "--output", type=Path, help="output directory (default: example build directory)")
    args = parser.parse_args()
    if sys.platform != "darwin":
        parser.error("macOS is required")
    folder, title = EXAMPLES[args.example]
    project = ROOT / "examples" / folder
    directory = (args.output or project / "build").resolve()
    target = directory / (title.replace(" ", "") + ".app")
    if os.path.lexists(target):
        parser.error(f"{target} already exists")
    qt = dict(line.split(":", 1) for line in run("qtpaths6", "--query").splitlines())
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=directory) as stage:
        binary = args.binary
        if binary is None:
            binary = Path(stage) / args.example
            prefix = os.pathsep.join(filter(None, [qt["QT_INSTALL_PREFIX"], os.getenv("CMAKE_PREFIX_PATH")]))
            run(ROOT / "target/release/some-lang", "build", "--manifest-path", project / "some.toml",
                "--entry", args.example, "-O2", "-o", binary, env={**os.environ, "CMAKE_PREFIX_PATH": prefix})
        app = Path(stage) / target.name
        bundle(app, args.example, title, binary, qt)
        # Reserve the name in case another build finished while this one ran.
        target.mkdir()
        app.rename(target)
    print(target)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit((error.stderr or error.stdout or str(error)).strip())
    except (OSError, ValueError) as error:
        sys.exit(str(error))
