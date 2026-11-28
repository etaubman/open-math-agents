import Erdos124Case
import FormalConjectures.ErdosProblems.«124»

/-! Equivalence with the pinned mixed-power sumset for the bases 3, 5, 6, 21. -/

namespace Erdos124Case

private theorem digits_to_set {d e n : ℕ} (h : Digits d e n) :
    ∃ t : Finset ℕ, (∀ i ∈ t, 2 ≤ i ∧ i < e+2) ∧ ∑ i ∈ t, d^i = n := by
  induction h with
  | zero => exact ⟨∅, by simp, by simp⟩
  | @skip e n h ih =>
    obtain ⟨t,ht,hs⟩ := ih
    exact ⟨t, fun i hi => ⟨(ht i hi).1,by have := (ht i hi).2; omega⟩,hs⟩
  | @take e n h ih =>
    obtain ⟨t,ht,hs⟩ := ih
    have fresh : e+2 ∉ t := fun he => (Nat.lt_irrefl _) (ht _ he).2
    refine ⟨insert (e+2) t, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · omega
      · obtain ⟨_,_⟩ := ht i hi
        omega
    · rw [Finset.sum_insert fresh,hs,Nat.add_comm]

private theorem set_to_digits {d : ℕ} (e : ℕ) (t : Finset ℕ)
    (h : ∀ i ∈ t, 2 ≤ i ∧ i < e+2) : Digits d e (∑ i ∈ t, d^i) := by
  induction e generalizing t with
  | zero =>
    have ht : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨_,_⟩ := h i hi
      omega
    simpa [ht] using (Digits.zero : Digits d 0 0)
  | succ e ih =>
    by_cases top : e+2 ∈ t
    · have he : ∀ i ∈ t.erase (e+2), 2 ≤ i ∧ i < e+2 := by
        intro i hi
        obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hi
        obtain ⟨_,_⟩ := h i hin
        omega
      have hsum := Finset.sum_erase_add t (fun i => d^i) top
      rw [← hsum]
      exact .take (ih _ he)
    · apply Digits.skip
      apply ih
      intro i hi
      have hne : i ≠ e+2 := fun eq => top (eq ▸ hi)
      obtain ⟨_,_⟩ := h i hi
      omega

private theorem digits_iff (d n : ℕ) :
    (∃ e, Digits d e n) ↔ n ∈ Erdos124.sumsOfDistinctPowers d 2 := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨t,ht,hs⟩ := digits_to_set he
    exact ⟨t, fun i hi => (ht i hi).1, hs⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t.sup id + 1, set_to_digits _ t ?_⟩
    intro i hi
    have hle : i ≤ t.sup id := Finset.le_sup (f := id) hi
    exact ⟨ht i hi,by omega⟩

open scoped Pointwise

def bases : Finset ℕ := {3,5,6,21}

theorem project_membership (n : ℕ) : Representable n ↔
    n ∈ ∑ d ∈ bases, Erdos124.sumsOfDistinctPowers d 2 := by
  have h3 : (3 : ℕ) ∉ ({5,6,21} : Finset ℕ) := by decide
  have h5 : (5 : ℕ) ∉ ({6,21} : Finset ℕ) := by decide
  have h6 : (6 : ℕ) ∉ ({21} : Finset ℕ) := by decide
  simp only [bases, Finset.sum_insert h3, Finset.sum_insert h5, Finset.sum_insert h6,
    Finset.sum_singleton, Set.mem_add, ← digits_iff]
  constructor
  · rintro ⟨s,x,y,z,w,hx,hy,hz,hw,hn⟩
    exact ⟨x,⟨_,hx⟩,y+(z+w),⟨y,⟨_,hy⟩,z+w,⟨z,⟨_,hz⟩,w,⟨_,hw⟩,rfl⟩,rfl⟩,by omega⟩
  · rintro ⟨x,⟨a,hx⟩,_,⟨y,⟨b,hy⟩,_,⟨z,⟨c,hz⟩,w,⟨f,hw⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨⟨a,b,c,f⟩,x,y,z,w,hx,hy,hz,hw,by omega⟩

/-- The exact last exception, in the sumset used in the project's pinned target. -/
theorem exact_last_exception_upstream :
    52566 ∉ ∑ d ∈ bases, Erdos124.sumsOfDistinctPowers d 2 ∧
    ∀ n : ℕ, 52566 < n → n ∈ ∑ d ∈ bases, Erdos124.sumsOfDistinctPowers d 2 :=
  ⟨fun h => last_gap ((project_membership _).mpr h),
   fun n hn => (project_membership n).mp (all_from_cutoff n hn)⟩

end Erdos124Case
