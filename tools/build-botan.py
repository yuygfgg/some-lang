#!/usr/bin/env python3
"""Build one static Botan installation for /crypto and /tls."""

import argparse
import hashlib
import os
import platform
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

RELEASE = "Botan-3.14.1"
SHA256 = "5b85cba0f014d344eb8e9919aee0a3bdc31e16acb05816410025be9bee1e0930"
PREFIX = Path(__file__).resolve().parents[1] / "target" / "botan"


def modules():
    common = [
        "tls13", "x25519", "ecdsa", "ed25519", "rsa", "emsa_pkcs1", "emsa_pssr",
        "pcurves_secp256r1", "pcurves_secp384r1", "pcurves_secp521r1",
        "chacha20poly1305", "chacha_simd32", "aes_hwaes", "ghash_cpu",
        "system_rng", "hmac_drbg", "auto_rng", "pem", "certstor_system",
    ]
    trust = {"Darwin": "certstor_system_macos", "Linux": "certstor_flatfile"}
    hardware = {
        "arm64": ["cpuid_aarch64", "sha1_armv8", "sha2_32_armv8", "sha2_64_armv8"],
        "x86_64": ["cpuid_x86", "sha1_x86", "sha2_32_x86", "sha2_64_avx2"],
    }
    return common + [trust[platform.system()]] + hardware[platform.machine()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help=f"local {RELEASE}.tar.xz for offline builds")
    parser.add_argument("-j", type=int, default=min(os.cpu_count() or 1, 6))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        archive = args.archive
        if archive is None:
            archive = Path(work) / f"{RELEASE}.tar.xz"
            urllib.request.urlretrieve(f"https://botan.randombit.net/releases/{archive.name}", archive)
        if hashlib.sha256(archive.read_bytes()).hexdigest() != SHA256:
            sys.exit(f"SHA-256 mismatch for {archive}")
        subprocess.run(["tar", "-xf", archive, "-C", work], check=True)
        source = Path(work) / RELEASE
        # Botan 3.14.1 assumes transitive standard includes with some libc++ versions.
        subprocess.run([
            sys.executable, "configure.py", f"--prefix={PREFIX}", "--cc=clang",
            "--cc-bin=clang++", "--extra-cxxflags=-include algorithm -include cerrno -include iterator",
            "--minimized-build", "--build-targets=static", "--disable-shared-library",
            "--without-documentation", "--no-install-python-module", "--build-tool=ninja",
            "--enable-modules=" + ",".join(modules()),
        ], cwd=source, check=True)
        subprocess.run(["ninja", f"-j{args.j}", "install"], cwd=source, check=True)
    print(f"Installed {RELEASE} in {PREFIX}")


if __name__ == "__main__":
    main()
