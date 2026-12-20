import Lake
open Lake DSL System

package someLang

-- Upstream targets Lean 4.36. Build its sources with the two API changes
-- for 4.37 until we can use a regular Lake dependency.
private def crushRev := "c021b7348aa70fbc52884655702e83b9022fef5e"

target crushSources pkg : FilePath := do
  let patch ← inputTextFile (pkg.dir / "crush-4.37.patch")
  let repo : GitRepo := ⟨pkg.buildDir / "crush"⟩
  buildFileAfterDep (repo.dir / "Crush.lean") patch (fun path => do
    unless ← repo.gitExists do
      IO.FS.createDirAll repo.dir
      repo.quietInit
    unless ← repo.testGit #["cat-file", "-e", crushRev] do
      repo.execGit #["fetch", "--depth=1", "https://github.com/AD1024/lean-crush", crushRev]
    repo.execGit #["checkout", crushRev, "--", "Crush", "Crush.lean", "LICENSE"]
    repo.execGit #["apply", (← IO.FS.realPath path).toString])
    (pure (BuildTrace.ofHash (Hash.ofString crushRev)))

lean_lib Crush where
  srcDir := ".lake/build/crush"
  globs := #[.one `Crush]
  needs := #[crushSources]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, false⟩]

target leanAbi pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "ffi" / "abi.c")
  buildO (pkg.buildDir / "abi.o") src #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2"]
    "cc" (do addLeanTrace; return BuildTrace.nil)

private def runtimeLinkArgs : Array String := run_io do
  let dir ← Lean.findSysroot
  return #["-Wl,-rpath," ++ (dir / "lib" / "lean").toString, "-lleanshared"]

-- The compiler builds SomeLang.Std from the source modules in std/.
-- Keep those generated modules on the search path without asking Lake
-- to resolve them as handwritten sources under SomeLang/.
private def coreRoots := #[
  `SomeLang.Aggregate, `SomeLang.Audit, `SomeLang.Bytes, `SomeLang.Compiler,
  `SomeLang.Float, `SomeLang.Host, `SomeLang.Machine, `SomeLang.Mir,
  `SomeLang.Numeric, `SomeLang.Proof, `SomeLang.Runtime, `SomeLang.Source,
  `SomeLang.Validate
]

-- The host library contains the interpreter, proof rules and elaborator.
-- It has no dependency on Cargo or any some-lang source file.
@[default_target]
lean_lib SomeLang where
  needs := #[crushSources]
  roots := coreRoots
  globs := #[.one `SomeLang] ++ coreRoots.map Glob.one
  -- Rust loads one shared library outside the Lake plugin loader.
  moreLinkObjs := #[leanAbi, `@/Crush:static]
  moreLinkArgs := runtimeLinkArgs
  defaultFacets := #[LeanLib.sharedFacet]
