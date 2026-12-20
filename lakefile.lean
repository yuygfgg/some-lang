import Lake
open Lake DSL

-- Give files in std/ and user projects the same library as files in lean/.
package someLangWorkspace

require someLang from "lean"

@[default_target]
target compiler : Dynlib := do
  let some lib ← findLeanLib? `SomeLang | error "missing SomeLang library"
  lib.shared.fetch
