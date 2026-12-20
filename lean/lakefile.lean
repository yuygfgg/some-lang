import Lake
open Lake DSL System

package someLang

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
  roots := coreRoots
  globs := #[.one `SomeLang] ++ coreRoots.map Glob.one
  moreLinkObjs := #[leanAbi]
  moreLinkArgs := runtimeLinkArgs
  defaultFacets := #[LeanLib.sharedFacet]
