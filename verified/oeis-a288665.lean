import Mathlib

/-!
# The iterate lengths in OEIS A288665

Source: https://oeis.org/A288665 and https://oeis.org/A288668
The words and the conjecture are due to Clark Kimberling.
A288668's initial values 2, 4, 5 at indices 0, 1, 2 are given by its
term table, generating function and LinearRecurrence program.
-/

namespace OMA.S_oeis_a288665

/-- A single left-to-right replacement pass. Unmatched characters are copied. -/
def scan : List Bool → List Bool
  | [] => []
  | [x] => [x]
  | false :: false :: w => [false, true, true, false] ++ scan w
  | true :: false :: w => [false, false, false] ++ scan w
  | x :: true :: w => x :: scan (true :: w)

def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => scan (word n)

def a288668 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | n + 3 => a288668 (n + 1) + 2 * a288668 n

private inductive Block where
  | a | b | c

private def code : Block → List Bool
  | .a => [false, false]
  | .b => [false, true, true, false]
  | .c => [false, true, false, false, false]

private def sub : Block → List Block
  | .a => [.b]
  | .b => [.c]
  | .c => [.a, .a, .b]

private theorem scan_code (w : List Block) :
    scan (w.flatMap code) = (w.flatMap sub).flatMap code := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [code, sub, scan, List.flatMap_append, ih]

private def blocks : ℕ → List Block
  | 0 => [.a]
  | n + 1 => (blocks n).flatMap sub

private theorem word_code (n : ℕ) : word n = (blocks n).flatMap code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change scan (word n) = _
    rw [ih]
    exact scan_code (blocks n)

private theorem length_relation (w : List Block) :
    ((((w.flatMap sub).flatMap sub).flatMap sub).flatMap code).length =
      ((w.flatMap sub).flatMap code).length + 2 * (w.flatMap code).length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [sub, code, List.flatMap_append] at ih ⊢ <;> omega

theorem main : ∀ n : ℕ, (word n).length = a288668 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => rfl
    | m + 3 =>
      have h : (word (m + 3)).length = (word (m + 1)).length + 2 * (word m).length := by
        simp only [word_code, blocks]
        exact length_relation (blocks m)
      rw [ih (m + 1) (by omega), ih m (by omega)] at h
      exact h

end OMA.S_oeis_a288665
