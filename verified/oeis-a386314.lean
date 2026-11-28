import Mathlib

/-!
# The greedy reduced-Collatz preimage sequence A386314

Source: https://oeis.org/A386314
Credit: @etaubman

The natural index `n` below represents OEIS index `n+1`. An accelerated
odd-to-odd step from `k` to odd `y` means precisely that 3k+1 equals a
power of two times y. The inputs and outputs enumerated here are positive
integers congruent to 1 or 5 modulo 6. The hypothesis uses ordinary,
unaccelerated Collatz trajectories.
-/

namespace OMA.S_oeis_a386314

def step (k : ℕ) : ℕ := if k % 2 = 0 then k / 2 else 3 * k + 1

inductive ReachesOne : ℕ → Prop
  | one : ReachesOne 1
  | back {k : ℕ} : ReachesOne (step k) → ReachesOne k

def Collatz : Prop := ∀ k : ℕ, 0 < k → ReachesOne k

def good (k : ℕ) : Prop := 0 < k ∧ k % 2 = 1 ∧ k % 3 ≠ 0

def reduced (k y : ℕ) : Prop := y % 2 = 1 ∧ ∃ e : ℕ, 3 * k + 1 = 2 ^ e * y

def eligible (s : Finset ℕ) (k : ℕ) : Prop :=
  good k ∧ k ∉ s ∧ (k = 1 ∨ ∃ y ∈ s, reduced k y)

noncomputable def pick (s : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ k, eligible s k then Nat.find h else 0

noncomputable def seen : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (pick (seen n)) (seen n)

noncomputable def term (n : ℕ) : ℕ := pick (seen n)

private lemma preimagesOne (B : ℕ) : ∃ k e : ℕ, B < k ∧ good k ∧ 3 * k + 1 = 2 ^ e := by
  induction B with
  | zero => exact ⟨5, 4, by decide, by norm_num [good], by decide⟩
  | succ B ih =>
    obtain ⟨k, e, hB, hgood, he⟩ := ih
    obtain ⟨hpos, hodd, hthree⟩ := hgood
    refine ⟨64*k + 21, 6 + e, by omega, ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [pow_add, ← he]
    ring

private lemma available (s : Finset ℕ) : ∃ k, eligible s k := by
  by_cases h : 1 ∈ s
  · let M := s.max' ⟨1, h⟩
    obtain ⟨k, e, hM, hg, he⟩ := preimagesOne M
    refine ⟨k, hg, ?_, Or.inr ⟨1, h, by decide, e, by simpa using he⟩⟩
    intro hx
    have := Finset.le_max' s k hx
    change k ≤ M at this
    omega
  · exact ⟨1, by norm_num [good], h, Or.inl rfl⟩

private lemma pickSpec (s : Finset ℕ) : eligible s (pick s) := by
  classical
  simpa only [pick, dif_pos (available s)] using Nat.find_spec (available s)

private lemma pickLe (s : Finset ℕ) {k : ℕ} (h : eligible s k) : pick s ≤ k := by
  classical
  simpa only [pick, dif_pos (available s)] using Nat.find_min' (available s) h

private lemma grow : Monotone seen := by
  apply monotone_nat_of_le_succ
  intro n a ha
  exact Finset.mem_insert_of_mem ha

private lemma earlier {i j : ℕ} (h : i < j) : term i ∈ seen j := by
  apply grow (show i + 1 ≤ j by omega)
  exact Finset.mem_insert_self _ _

private lemma termInj : Function.Injective term := by
  have diff : ∀ {i j : ℕ}, i < j → term i ≠ term j := by
    intro i j hij eq
    have hx := earlier hij
    rw [eq] at hx
    exact (pickSpec (seen j)).2.1 hx
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (diff hij h).elim
  · exact hij
  · exact (diff hij h.symm).elim

private lemma appearsOfMem {k n : ℕ} (h : k ∈ seen n) : ∃ i, term i = k := by
  induction n with
  | zero => simp [seen] at h
  | succ n ih =>
    rcases Finset.mem_insert.mp h with he | ht
    · exact ⟨n, he.symm⟩
    · exact ih ht

/-- After k becomes eligible, the distinct subsequent picks cannot all be at most k. -/
private lemma appearsFromParent {k y : ℕ} (hk : good k) (hr : reduced k y)
    (hp : ∃ n, term n = y) : ∃ n, term n = k := by
  classical
  by_contra none
  obtain ⟨p, he⟩ := hp
  have bound (j : ℕ) : term (p + 1 + j) ≤ k := by
    apply pickLe
    refine ⟨hk, fun h => none (appearsOfMem h), Or.inr ⟨y, ?_, hr⟩⟩
    rw [← he]
    exact earlier (by omega)
  let f (i : Fin (k + 2)) : Fin (k + 1) :=
    ⟨term (p + 1 + i.val), Nat.lt_succ_of_le (bound i.val)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have same : term (p + 1 + a.val) = term (p + 1 + b.val) := congrArg Fin.val eq
    have eq' := termInj same
    exact Fin.ext (by omega)
  have impossible := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at impossible
  omega

private lemma appearsOne : ∃ i, term i = 1 := by
  refine ⟨0, ?_⟩
  have lo := (pickSpec (seen 0)).1.1
  have hi : term 0 ≤ 1 := pickLe _ ⟨by norm_num [good], by simp [seen], Or.inl rfl⟩
  change 0 < term 0 at lo
  omega

private lemma stripAppears {k : ℕ} (h : ReachesOne k) (hk : 0 < k) (h3 : k % 3 ≠ 0) :
    ∃ y e : ℕ, good y ∧ k = 2 ^ e * y ∧ ∃ n, term n = y := by
  induction h with
  | one => exact ⟨1, 0, by norm_num [good], by decide, appearsOne⟩
  | @back k hr ih =>
    by_cases even : k % 2 = 0
    · have hs : step k = k / 2 := if_pos even
      rw [hs] at ih
      have pos : 0 < k / 2 := by omega
      have mod3 : (k / 2) % 3 ≠ 0 := by omega
      obtain ⟨y, e, hy, he, hn⟩ := ih pos mod3
      refine ⟨y, e+1, hy, ?_, hn⟩
      calc
        k = (k / 2) * 2 := by omega
        _ = 2 ^ (e + 1) * y := by rw [he, pow_succ]; ring
    · have hs : step k = 3*k+1 := if_neg even
      rw [hs] at ih
      obtain ⟨y, e, hy, he, hn⟩ := ih (by omega) (by omega)
      have hg : good k := ⟨hk, by omega, h3⟩
      exact ⟨k, 0, hg, by simp, appearsFromParent hg ⟨hy.2.1, e, he⟩ hn⟩

theorem main : Collatz → Function.Injective term ∧
    (∀ n, good (term n)) ∧ (∀ k, good k → ∃ n, term n = k) := by
  intro hc
  refine ⟨termInj, fun n => (pickSpec (seen n)).1, ?_⟩
  intro k hg
  obtain ⟨y, e, hy, he, hn⟩ := stripAppears (hc k hg.1) hg.1 hg.2.2
  cases e with
  | zero =>
    simp only [pow_zero, one_mul] at he
    rwa [he]
  | succ e =>
    have odd := hg.2.1
    have twice : k = 2 * (2 ^ e * y) := by rw [he, pow_succ]; ring
    omega

end OMA.S_oeis_a386314
