import Lean

/-! The driver suspends elaboration at each top-level MIR binding. The driver
resolves the selector in the current project and supplies one concrete graph. -/

namespace SomeLang.Compiler

open Lean

structure Request where
  name : Name
  file : String
  entry : String
  selector : String

syntax "some_lang " ident &"function" str : command
syntax "some_lang " ident " from " str &"function" str : command
syntax "some_lang " ident " from " str &"entry" str &"function" str : command

def request? (ns : Name) (cmd : Syntax) : Option Request :=
  match cmd with
  | `(command| some_lang $id:ident function $selector:str) =>
    some ⟨ns ++ id.getId, "", "", selector.getString⟩
  | `(command| some_lang $id:ident from $file:str function $selector:str) =>
    some ⟨ns ++ id.getId, file.getString, "", selector.getString⟩
  | `(command| some_lang $id:ident from $file:str entry $entry:str function $selector:str) =>
    some ⟨ns ++ id.getId, file.getString, entry.getString, selector.getString⟩
  | _ => none

end SomeLang.Compiler
