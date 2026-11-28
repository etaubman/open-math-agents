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

private inductive Block where
  | a | b | c | d | e | p
  deriving DecidableEq

private def code : Block → List Bool
  | .a => [true]
  | .b => [true, false]
  | .c => [true, false, false]
  | .d => [true, false, false, false]
  | .e => [true, false, false, false, false]
  | .p => [false, false, false]

private def sub : Block → List Block
  | .a => [.b]
  | .b => [.c]
  | .c => [.e, .a]
  | .d => [.e, .b]
  | .e => [.e, .d, .a]
  | .p => [.p, .b]

private theorem lone_zero (w : List Block) (h : Block.p ∉ w) :
    scan (false :: w.flatMap code) = false :: scan (w.flatMap code) := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> first | rfl | simp_all

private theorem scan_code (w : List Block) (h : Block.p ∉ w) :
    scan (w.flatMap code) = (w.flatMap sub).flatMap code := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hn : Block.p ∉ w := fun hw => h (List.mem_cons_of_mem _ hw)
    have hi := ih hn
    cases b <;> simp_all [code, sub, scan, List.flatMap_append, lone_zero w hn]

private def tails : ℕ → List Block
  | 0 => [.a]
  | n + 1 => .b :: (tails n).flatMap sub

private theorem tail_good (n : ℕ) : Block.p ∉ tails n := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro h
    have h' : Block.p ∈ (tails n).flatMap sub := by simpa [tails] using h
    obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp h'
    cases b <;> simp_all [sub]

private def blocks (n : ℕ) : List Block := .p :: tails n

private theorem blocks_succ (n : ℕ) : blocks (n + 1) = (blocks n).flatMap sub := rfl

private theorem word_code (n : ℕ) : word (n + 1) = (blocks n).flatMap code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change scan (word (n + 1)) = _
    rw [ih, blocks_succ]
    simp [blocks, code, sub, scan, List.flatMap_append, lone_zero _ (tail_good n),
      scan_code _ (tail_good n)]

private def lengthAt : ℕ → List Block → ℕ
  | 0, w => (w.flatMap code).length
  | j + 1, w => lengthAt j (w.flatMap sub)

private theorem length_append (j : ℕ) (u w : List Block) :
    lengthAt j (u ++ w) = lengthAt j u + lengthAt j w := by
  induction j generalizing u w with
  | zero => simp [lengthAt, List.flatMap_append]
  | succ j ih => simp [lengthAt, List.flatMap_append, ih]

private theorem length_relation (w : List Block) :
    lengthAt 5 w + 3 * lengthAt 3 w + 3 * lengthAt 1 w =
    3 * lengthAt 4 w + 3 * lengthAt 2 w + lengthAt 0 w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hb : lengthAt 5 [b] + 3 * lengthAt 3 [b] + 3 * lengthAt 1 [b] =
        3 * lengthAt 4 [b] + 3 * lengthAt 2 [b] + lengthAt 0 [b] := by
      cases b <;> decide +kernel
    rw [show b :: w = [b] ++ w from rfl]
    simp only [length_append]
    omega

theorem main : ∀ n : ℕ, (word n).length = a288380 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | m + 6 =>
      have hr : (word (m + 6)).length + 3 * (word (m + 4)).length + 3 * (word (m + 2)).length =
          3 * (word (m + 5)).length + 3 * (word (m + 3)).length + (word (m + 1)).length := by
        simpa only [word_code, blocks_succ, lengthAt] using length_relation (blocks m)
      rw [ih (m + 1) (by omega), ih (m + 2) (by omega), ih (m + 3) (by omega),
        ih (m + 4) (by omega), ih (m + 5) (by omega)] at hr
      change (word (m + 6)).length = 3 * a288380 (m + 5) + 3 * a288380 (m + 3) +
        a288380 (m + 1) - (3 * a288380 (m + 4) + 3 * a288380 (m + 2))
      omega

#print axioms main

end OMA.S_oeis_a288380
