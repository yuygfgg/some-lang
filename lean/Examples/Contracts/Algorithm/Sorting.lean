import Examples.Contracts.Algorithm.Sort
import Examples.Contracts.Algorithm.StableSort

/-! The two public sorting contracts and their captured callers. -/

namespace SomeLang.Examples.Contracts.Algorithm

-- These apply only to the specified entry and observed inputs. An
-- execution certificate is still a premise of every application.
attribute [some_contract] Sort.checked_order_exact Sort.checked_order_sound
  Sort.Move.checked_order_exact Sort.Move.checked_order_sound
  StableSort.checked_order_exact StableSort.checked_order_sound

end SomeLang.Examples.Contracts.Algorithm
