import Mathlib

/-!
The map 00→0101, 10→010 sends the blocks 010, 0010 and 10 to B, ACC
and A respectively, where A=010, B=0010, C=10. The final 1 is fixed.
Sources: https://oeis.org/A288520 and https://oeis.org/A288523
-/

namespace OMA.S_oeis_a288520

def scan : List Bool → List Bool
  | [] => []
  | [x] => [x]
  | false :: false :: w => [false, true, false, true] ++ scan w
  | true :: false :: w => [false, true, false] ++ scan w
  | x :: true :: w => x :: scan (true :: w)

def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => scan (word n)

def a288523 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 8
  | 4 => 11
  | n + 5 => a288523 (n + 4) + a288523 (n + 3) + a288523 (n + 2) - 2 * a288523 (n + 1)

private inductive Block where
  | a | b | c

private def code : Block → List Bool
  | .a => [false, true, false]
  | .b => [false, false, true, false]
  | .c => [true, false]

private def sub : Block → List Block
  | .a => [.b]
  | .b => [.a, .c, .c]
  | .c => [.a]

private theorem scan_code (w : List Block) :
    scan (w.flatMap code ++ [true]) = (w.flatMap sub).flatMap code ++ [true] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [code, sub, scan, List.flatMap_append, ih]

private def blocks : ℕ → List Block
  | 0 => [.a]
  | n + 1 => (blocks n).flatMap sub

private theorem word_code (n : ℕ) : word (n + 1) = (blocks n).flatMap code ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change scan (word (n + 1)) = _
    rw [ih]
    exact scan_code (blocks n)

private theorem length_relation (w : List Block) :
    (((((w.flatMap sub).flatMap sub).flatMap sub).flatMap sub).flatMap code).length +
      2 * (w.flatMap code).length = ((((w.flatMap sub).flatMap sub).flatMap sub).flatMap code).length +
      (((w.flatMap sub).flatMap sub).flatMap code).length + ((w.flatMap sub).flatMap code).length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [sub, code, List.flatMap_append] at ih ⊢ <;> omega

theorem main : ∀ n : ℕ, (word n).length = a288523 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | m + 5 =>
      have hr : (word (m + 5)).length + 2 * (word (m + 1)).length =
          (word (m + 4)).length + (word (m + 3)).length + (word (m + 2)).length := by
        simp only [word_code, blocks, List.length_append, List.length_cons, List.length_nil]
        have hh := length_relation (blocks m)
        omega
      rw [ih (m + 1) (by omega), ih (m + 2) (by omega), ih (m + 3) (by omega), ih (m + 4) (by omega)] at hr
      change (word (m + 5)).length = a288523 (m + 4) + a288523 (m + 3) +
        a288523 (m + 2) - 2 * a288523 (m + 1)
      omega

#print axioms main

end OMA.S_oeis_a288520
