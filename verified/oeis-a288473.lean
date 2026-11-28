import Mathlib

/-!
OEIS A288473 and A288476, on lengths of iterates of a binary substitution.
Sources: https://oeis.org/A288473 and https://oeis.org/A288476
-/

namespace OMA.S_oeis_a288473

def scan : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | false :: false :: w => [false, true, false, true] ++ scan w
  | false :: true :: w => [false, false, true, true] ++ scan w
  | true :: w => [false, true, true] ++ scan w

def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => scan (word n)

def a288476 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | n + 3 => a288476 (n + 2) + 4 * a288476 (n + 1) - 2 * a288476 n

private inductive Block where
  | x | y | z

private def code : Block → List Bool
  | .x => [false, false]
  | .y => [false, true]
  | .z => [true]

private def sub : Block → List Block
  | .x => [.y, .y]
  | .y => [.x, .z, .z]
  | .z => [.y, .z]

private theorem scan_code (w : List Block) :
    scan (w.flatMap code) = (w.flatMap sub).flatMap code := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [code, sub, scan, List.flatMap_append, ih]

private def blocks : ℕ → List Block
  | 0 => [.x]
  | n + 1 => (blocks n).flatMap sub

private theorem word_code (n : ℕ) : word n = (blocks n).flatMap code := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [word, blocks, ih] using scan_code (blocks n)

private theorem length_relation (w : List Block) :
    ((((w.flatMap sub).flatMap sub).flatMap sub).flatMap code).length +
      2 * (w.flatMap code).length =
    (((w.flatMap sub).flatMap sub).flatMap code).length +
      4 * ((w.flatMap sub).flatMap code).length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [sub, code, List.flatMap_append] at ih ⊢ <;> omega

theorem main : ∀ n : ℕ, (word n).length = a288476 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => rfl
    | m + 3 =>
      have hr : (word (m + 3)).length + 2 * (word m).length =
          (word (m + 2)).length + 4 * (word (m + 1)).length := by
        simpa only [word_code, blocks] using length_relation (blocks m)
      rw [ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega)] at hr
      rw [a288476]
      omega

#print axioms main

end OMA.S_oeis_a288473
