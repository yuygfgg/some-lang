import SomeLang.Std.Algorithm.Calls

/-! Use the first byte field of each Item as its key. Keep the tag in
the observed value so reversing a tie changes the output sequence. -/

namespace SomeLang.Examples.Contracts.Algorithm.StableSort

def recordKey : Std.Algorithm.SortKey where
  accepts t := t matches .aggregate _
  value
    | .aggregate _ _ (.present (.int .u8 n) _) => n.toNat
    | _ => 0

end SomeLang.Examples.Contracts.Algorithm.StableSort
