import Mathlib

/-!
# The greedy Collatz preimage sequence A261702

Source: https://oeis.org/A261702
Credit: @etaubman

The index in `term` counts from zero, so `term n` is OEIS a(n+1).
One is initially eligible. Thereafter the new entries are exactly the
unseen positive integers whose Collatz successors have appeared.
-/

namespace OMA.S_oeis_a261702

def step (k : ℕ) : ℕ := if k % 2 = 0 then k / 2 else 3 * k + 1

inductive ReachesOne : ℕ → Prop
  | one : ReachesOne 1
  | back {k : ℕ} : ReachesOne (step k) → ReachesOne k

def Collatz : Prop := ∀ k : ℕ, 0 < k → ReachesOne k

def eligible (s : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ s ∧ (k = 1 ∨ step k ∈ s)

noncomputable def pick (s : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ k, eligible s k then Nat.find h else 0

noncomputable def seen : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (pick (seen n)) (seen n)

noncomputable def term (n : ℕ) : ℕ := pick (seen n)

private lemma available (s : Finset ℕ) : ∃ k, eligible s k := by
  by_cases h : 1 ∈ s
  · let M := s.max' ⟨1, h⟩
    have hm : M ∈ s := Finset.max'_mem _ _
    have hpos : 1 ≤ M := Finset.le_max' _ _ h
    refine ⟨2 * M, by omega, ?_, Or.inr ?_⟩
    · intro hx
      have := Finset.le_max' s (2 * M) hx
      change 2 * M ≤ M at this
      omega
    · have he : step (2 * M) = M := by simp [step]
      simpa only [he] using hm
  · exact ⟨1, by decide, h, Or.inl rfl⟩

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
private lemma appearsFromParent {k : ℕ} (hk : 0 < k)
    (hp : ∃ n, term n = step k) : ∃ n, term n = k := by
  classical
  by_contra none
  obtain ⟨p, he⟩ := hp
  have bound (j : ℕ) : term (p + 1 + j) ≤ k := by
    apply pickLe
    refine ⟨hk, fun h => none (appearsOfMem h), Or.inr ?_⟩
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

theorem main : Collatz → Function.Injective term ∧
    (∀ n, 0 < term n) ∧ (∀ k : ℕ, 0 < k → ∃ n, term n = k) := by
  intro hc
  refine ⟨termInj, fun n => (pickSpec (seen n)).1, ?_⟩
  intro k hk
  have reaches := hc k hk
  induction reaches with
  | one =>
    refine ⟨0, ?_⟩
    have lo := (pickSpec (seen 0)).1
    have hi : term 0 ≤ 1 := pickLe _ ⟨by decide, by simp [seen], Or.inl rfl⟩
    change 0 < term 0 at lo
    omega
  | @back k h ih =>
    apply appearsFromParent hk
    apply ih
    unfold step
    split <;> omega

end OMA.S_oeis_a261702
