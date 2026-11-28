import Mathlib

/-!
OEIS A288380 conjectures an iteration-length formula for A288377.
Sources: https://oeis.org/A288380 and https://oeis.org/A288377
-/

namespace OMA.S_oeis_a288380

def scan : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | false :: false :: w => [false, false, false, true] ++ scan w
  | false :: true :: w => [false, true, false] ++ scan w
  | true :: w => [true, false] ++ scan w

def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => scan (word n)

def a288380 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 7
  | 3 => 11
  | 4 => 20
  | n + 5 => 3 * a288380 (n + 4) + 3 * a288380 (n + 2) + a288380 n -
      (3 * a288380 (n + 3) + 3 * a288380 (n + 1))

theorem main : ∀ n : ℕ, (word n).length = a288380 n := by
  sorry

end OMA.S_oeis_a288380
