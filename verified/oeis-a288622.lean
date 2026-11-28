import Mathlib

/-!
The A288622 mapping replaces 00 by 0110 and 1 by 01. Starting at the first
iterate, the words consist of blocks 1, 01, 001 followed by a final zero.
Sources: https://oeis.org/A288622 and https://oeis.org/A288465
-/

namespace OMA.S_oeis_a288622

def scan : List Bool → List Bool
  | [] => []
  | [false] => [false]
  | false :: false :: w => [false, true, true, false] ++ scan w
  | false :: true :: w => [false, false, true] ++ scan w
  | true :: w => [false, true] ++ scan w

def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => scan (word n)

def a288465 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 10
  | n + 4 => 2 * a288465 (n + 3) - a288465 n

private inductive Block where
  | a | b | c

private def code : Block → List Bool
  | .a => [true]
  | .b => [false, true]
  | .c => [false, false, true]

private def sub : Block → List Block
  | .a => [.b]
  | .b => [.c]
  | .c => [.b, .a, .c]

private theorem scan_code (w : List Block) :
    scan (w.flatMap code ++ [false]) = (w.flatMap sub).flatMap code ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [code, sub, scan, List.flatMap_append, ih]

private def blocks : ℕ → List Block
  | 0 => [.b, .a]
  | n + 1 => (blocks n).flatMap sub

private theorem word_code (n : ℕ) : word (n + 1) = (blocks n).flatMap code ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change scan (word (n + 1)) = _
    rw [ih]
    exact scan_code (blocks n)

private theorem length_relation (w : List Block) :
    (((((w.flatMap sub).flatMap sub).flatMap sub).flatMap sub).flatMap code).length +
      (w.flatMap code).length = 2 * ((((w.flatMap sub).flatMap sub).flatMap sub).flatMap code).length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [sub, code, List.flatMap_append] at ih ⊢ <;> omega

theorem main : ∀ n : ℕ, (word n).length = a288465 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | m + 5 =>
      have hr : (word (m + 5)).length + (word (m + 1)).length =
          2 * (word (m + 4)).length := by
        simp only [word_code, blocks, List.length_append, List.length_cons, List.length_nil]
        have hh := length_relation (blocks m)
        omega
      rw [ih (m + 1) (by omega), ih (m + 4) (by omega)] at hr
      change (word (m + 5)).length = 2 * a288465 (m + 4) - a288465 (m + 1)
      omega

#print axioms main

end OMA.S_oeis_a288622
