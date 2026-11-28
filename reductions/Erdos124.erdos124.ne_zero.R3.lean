import FormalConjectures.ErdosProblems.«124»

/-! A sharp bound for the reciprocal weight of an admissible subtuple in Erdős 124. -/
namespace OMA.R_Erdos124_erdos124_ne_zero_R3
open Finset Filter Erdos124
open scoped Pointwise

private theorem table : ∀ D ∈ (Icc 3 9 : Finset ℕ).powerset,
    1 ≤ (∑ a ∈ D, (a-1:ℚ)⁻¹) → D.gcd id = 1 →
    ∃ E ∈ D.powerset, 1 ≤ (∑ a ∈ E, (a-1:ℚ)⁻¹) ∧ E.gcd id = 1 ∧ ((∑ a ∈ E, (a-1:ℚ)⁻¹) < 10/9 ∨ E={3,5,6,7}) := by
  decide +kernel

private theorem smallBounds : ∀ g ∈ (Icc 2 9 : Finset ℕ),
    (∑ a ∈ (((Icc 3 9).filter (fun d => g ∣ d)) : Finset ℕ), (a-1:ℚ)⁻¹) + (g/2 : ℕ)/ (9:ℚ) < 1 := by
  decide +kernel

private theorem subgcd {X Y : Finset ℕ} (hs : X ⊆ Y) (h : X.gcd id = 1) :
    Y.gcd id = 1 := by
  apply Nat.dvd_one.mp
  rw [← h]
  exact Finset.dvd_gcd (fun _ hx => Finset.gcd_dvd (hs hx))

private theorem repair {D : Finset ℕ} (hD : D.gcd id = 1) (g : ℕ) (hg : 0 < g) :
    ∃ E ⊆ D, Nat.gcd g (E.gcd id) = 1 ∧ E.card ≤ g/2 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases one : g=1
    · exact ⟨∅,empty_subset D,by simp [one],by simp⟩
    have ex : ∃ d ∈ D, ¬ g ∣ d := by
      by_contra! h
      have z : g ∣ D.gcd id := Finset.dvd_gcd h
      rw [hD] at z
      exact one (Nat.dvd_one.mp z)
    obtain ⟨d,hd,hn⟩ := ex
    let r := Nat.gcd g d
    have dvd : r ∣ g := Nat.gcd_dvd_left .. 
    have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hg
    have hlt : r < g := lt_of_le_of_ne (Nat.le_of_dvd hg dvd) (fun h => hn (Nat.gcd_eq_left_iff_dvd.mp h))
    have half : 2*r ≤ g := by
      obtain ⟨c,hc⟩ := dvd
      have htwo : 2 ≤ c := by
        rcases c with _|c
        · simp_all
        rcases c with _|c
        · simp_all
        omega
      calc 2*r = r*2 := by omega
           _ ≤ r*c := Nat.mul_le_mul_left r htwo
           _ = g := hc.symm
    obtain ⟨E,hE,he,hc⟩ := ih r hlt hr
    refine ⟨insert d E, insert_subset hd hE, ?_, ?_⟩
    · rw [Finset.gcd_insert]; change Nat.gcd g (Nat.gcd d (E.gcd id)) = 1
      rw [← Nat.gcd_assoc]; exact he
    · have hcard := Finset.card_insert_le d E
      by_cases h1 : r=1 <;> omega

private theorem weightMono {X Y : Finset ℕ} (hs : X ⊆ Y) (hY : ∀ d ∈ Y, 3 ≤ d) :
    (∑ a ∈ X, (a-1:ℚ)⁻¹) ≤ (∑ a ∈ Y, (a-1:ℚ)⁻¹) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hs
  intro d hd _
  have : (3:ℚ) ≤ d := by exact_mod_cast hY d hd
  exact inv_nonneg.mpr (by linarith)

private theorem weightBound {X : Finset ℕ} {m : ℕ} (hm : 2 ≤ m) (hX : ∀ d ∈ X, m ≤ d) :
    (∑ a ∈ X, (a-1:ℚ)⁻¹) ≤ X.card / (m-1:ℚ) := by
  calc ∑ d ∈ X, (d-1:ℚ)⁻¹ ≤ ∑ _d ∈ X, (m-1:ℚ)⁻¹ := by
         apply Finset.sum_le_sum
         intro d hd
         have a : (2:ℚ) ≤ m := by exact_mod_cast hm
         have b : (m:ℚ) ≤ d := by exact_mod_cast hX d hd
         exact inv_anti₀ (by linarith) (by linarith)
       _ = _ := by simp [div_eq_mul_inv]

/-- Any gcd-one set containing all small bases must equal a weight-minimal
high-weight input, since omitting any one of its larger bases costs at most 1/9. -/
private theorem retain {D F : Finset ℕ}
    (hmin : ∀ d ∈ D, (D.erase d).gcd id = 1 → (∑ a ∈ (D.erase d), (a-1:ℚ)⁻¹) < 1)
    (hw : 10/9 ≤ (∑ a ∈ D, (a-1:ℚ)⁻¹)) (hF : F ⊆ D) (hg : F.gcd id = 1)
    (hsmall : ∀ d ∈ D, d ≤ 9 → d ∈ F) : D ⊆ F := by
  intro d hd
  by_contra hn
  have big : 10 ≤ d := by by_contra! small; exact hn (hsmall d hd (by omega))
  have hsub : F ⊆ D.erase d := by
    intro a ha
    exact mem_erase.mpr ⟨fun he => hn (he ▸ ha),hF ha⟩
  have no := hmin d hd (subgcd hsub hg)
  have split : (d-1:ℚ)⁻¹ + (∑ a ∈ (D.erase d), (a-1:ℚ)⁻¹) = (∑ a ∈ D, (a-1:ℚ)⁻¹) :=
    Finset.add_sum_erase D (fun j : ℕ => (j-1:ℚ)⁻¹) hd
  have b : (10:ℚ) ≤ d := by exact_mod_cast big
  have w : (d-1:ℚ)⁻¹ ≤ 1/9 := by
    rw [inv_eq_one_div]; apply (div_le_div_iff₀ (by linarith) (by norm_num)).2
    linarith
  linarith

private theorem minimalSmall {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hg : D.gcd id=1)
    (hw : 10/9 ≤ (∑ a ∈ D, (a-1:ℚ)⁻¹))
    (hmin : ∀ d ∈ D, (D.erase d).gcd id = 1 → (∑ a ∈ (D.erase d), (a-1:ℚ)⁻¹) < 1) :
    D ⊆ Icc 3 9 := by
  classical
  let S := D.filter (· ≤ 9)
  have hS : S ⊆ D := filter_subset _ _
  by_cases hs : S.Nonempty
  · let g := S.gcd id
    obtain ⟨a,ha⟩ := hs
    have da : g ∣ a := Finset.gcd_dvd ha
    have ha3 := hD a (hS ha)
    have ha9 : a ≤ 9 := (mem_filter.mp ha).2
    have hpos : 0 < g := Nat.pos_of_dvd_of_pos da (by omega)
    have h9 : g ≤ 9 := le_trans (Nat.le_of_dvd (by omega) da) ha9
    obtain ⟨E,hE,he,hc⟩ := repair hg g hpos
    have hret : D ⊆ S ∪ E := retain hmin hw (union_subset hS hE)
      (by rw [gcd_union]; exact he) (fun d hd h9 => mem_union_left _ (mem_filter.mpr ⟨hd,h9⟩))
    by_cases h1 : g=1
    · have ec : E.card=0 := by omega
      have emp := Finset.card_eq_zero.mp ec
      intro d hd
      have hh := hret hd
      rw [emp,union_empty] at hh
      exact mem_Icc.mpr ⟨hD d hd,(mem_filter.mp hh).2⟩
    · have hsubset : S ⊆ (Icc 3 9).filter (fun d => g ∣ d) := by
        intro d hd
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hD d (hS hd),(mem_filter.mp hd).2⟩,Finset.gcd_dvd hd⟩
      have hfirst := weightMono hsubset (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
      have diffsub : D \ S ⊆ E := by
        intro d hd
        exact (mem_union.mp (hret (mem_sdiff.mp hd).1)).resolve_left (mem_sdiff.mp hd).2
      have hcard := (Finset.card_le_card diffsub).trans hc
      have hsecond := weightBound (X:=D \ S) (m:=10) (by decide) (by
        intro d hd
        obtain ⟨h,n⟩ := mem_sdiff.mp hd
        by_contra! bad
        exact n (mem_filter.mpr ⟨h,by omega⟩))
      have hcardQ : ((D \ S).card : ℚ) ≤ (g/2 : ℕ) := by exact_mod_cast hcard
      have sep : (∑ a ∈ (D \ S), (a-1:ℚ)⁻¹) + (∑ a ∈ S, (a-1:ℚ)⁻¹) = (∑ a ∈ D, (a-1:ℚ)⁻¹) := Finset.sum_sdiff hS
      have bound := smallBounds g (mem_Icc.mpr ⟨by omega,h9⟩)
      norm_num at hsecond
      exfalso
      linarith
  · by_cases empty : D = ∅
    · simp [empty]
    obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let m := D.min' ⟨d,hd⟩
    have hm : m ∈ D := Finset.min'_mem .. 
    have low : 10 ≤ m := by
      by_contra! small
      exact hs ⟨m,mem_filter.mpr ⟨hm,by omega⟩⟩
    obtain ⟨E,hE,he,hc⟩ := repair hg m (by omega)
    have keep : D ⊆ insert m E := retain hmin hw (insert_subset hm hE)
      (by rw [gcd_insert]; exact he) (fun a ha small => (hs ⟨a,mem_filter.mpr ⟨ha,small⟩⟩).elim)
    have hcard := (Finset.card_le_card keep).trans (Finset.card_insert_le m E)
    have smaller : D.card < m-1 := by omega
    have hq : (D.card:ℚ) < (m:ℚ)-1 := by
      have n : D.card+1 < m := by omega
      have h : (D.card : ℚ)+1 < m := by exact_mod_cast n
      linarith
    have wb := weightBound (X:=D) (m:=m) (by omega) (fun a ha => Finset.min'_le D a ha)
    have mq : (10:ℚ) ≤ m := by exact_mod_cast low
    have div : (D.card:ℚ)/(m-1:ℚ)<1 := (div_lt_one (by linarith)).mpr hq
    exfalso
    linarith

/-- The sharp reduction on admissible base sets. -/
theorem restrictedCore (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (hw : 1 ≤ (∑ a ∈ D, (a-1:ℚ)⁻¹))
    (hg : D.gcd id=1) :
    ∃ E ⊆ D, 1 ≤ (∑ a ∈ E, (a-1:ℚ)⁻¹) ∧ E.gcd id = 1 ∧ ((∑ a ∈ E, (a-1:ℚ)⁻¹) < 10/9 ∨ E={3,5,6,7}) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases easy : (∑ a ∈ D, (a-1:ℚ)⁻¹) < 10/9
    · exact ⟨D,Subset.rfl,hw,hg,Or.inl easy⟩
    by_cases rem : ∃ d ∈ D, (D.erase d).gcd id=1 ∧ 1 ≤ (∑ a ∈ (D.erase d), (a-1:ℚ)⁻¹)
    · obtain ⟨d,hd,hg',hw'⟩ := rem
      obtain ⟨E,hE,hr⟩ := ih (D.erase d) (Finset.erase_ssubset hd)
        (fun a ha => hD a (mem_erase.mp ha).2) hw' hg'
      exact ⟨E,hE.trans (erase_subset ..),hr⟩
    · have hmin : ∀ d ∈ D, (D.erase d).gcd id = 1 → (∑ a ∈ (D.erase d), (a-1:ℚ)⁻¹) < 1 := by
        intro d hd hh
        by_contra! bad
        exact rem ⟨d,hd,hh,bad⟩
      have hsmall := minimalSmall hD hg (by linarith) hmin
      obtain ⟨E,hs,hr⟩ := table D (mem_powerset.mpr hsmall) hw hg
      exact ⟨E,mem_powerset.mp hs,hr⟩

/-- No smaller universal constant works. -/
theorem sharpness :
    (∑ a ∈ ({3,5,6,7} : Finset ℕ), (a-1:ℚ)⁻¹) = 67/60 ∧ ({3,5,6,7}:Finset ℕ).gcd id=1 ∧
    ∀ E ∈ ({3,5,6,7}:Finset ℕ).powerset, 1 ≤ (∑ a ∈ E, (a-1:ℚ)⁻¹) → E={3,5,6,7} := by
  decide +kernel

theorem sharpCore (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (hw : 1 ≤ (∑ a ∈ D, (a-1:ℚ)⁻¹))
    (hg : D.gcd id=1) :
    ∃ E ⊆ D, 1 ≤ (∑ a ∈ E, (a-1:ℚ)⁻¹) ∧ E.gcd id=1 ∧ (∑ a ∈ E, (a-1:ℚ)⁻¹) ≤ 67/60 := by
  obtain ⟨E,hE,hw',hg',small|fixed⟩ := restrictedCore D hD hw hg
  · exact ⟨E,hE,hw',hg',by linarith⟩
  · exact ⟨E,hE,hw',hg',by rw [fixed,sharpness.1]⟩

private theorem lift {E D : Finset ℕ} {k n : ℕ} (sub : E ⊆ D)
    (hn : n ∈ ∑ d ∈ E, sumsOfDistinctPowers d k) :
    n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  classical
  obtain ⟨f,hf,he⟩ := (Set.mem_finsetSum ..).mp hn
  let z := fun d => if d ∈ E then f d else 0
  apply (Set.mem_finsetSum ..).mpr
  refine ⟨z,?_,?_⟩
  · intro d _
    by_cases h : d ∈ E
    · simpa [z,h] using hf h
    · simp only [z,if_neg h]
      exact ⟨∅,by simp,by simp⟩
  · calc ∑ d ∈ D, z d = ∑ d ∈ E, z d :=
           (Finset.sum_subset sub (fun d _ hd => if_neg hd)).symm
         _ = ∑ d ∈ E, f d := Finset.sum_congr rfl (fun _ hd => if_pos hd)
         _ = n := he

def H1 : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
    1 ≤ ∑ d ∈ D, (d-1:ℚ)⁻¹ → (∑ d ∈ D, (d-1:ℚ)⁻¹) < 10/9 → D.gcd id=1 →
    ∀ᶠ n : ℕ in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k

def H2 : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∀ᶠ n : ℕ in atTop,
    n ∈ ∑ d ∈ ({3,5,6,7}:Finset ℕ), sumsOfDistinctPowers d k

theorem main : H1 → H2 → type_of% @Erdos124.erdos124.ne_zero := by
  intro h1 h2 k hk D hD hw hg
  obtain ⟨E,sub,hw',hg',small⟩ := restrictedCore D hD hw hg
  have hE : ∀ᶠ n : ℕ in atTop, n ∈ ∑ d ∈ E, sumsOfDistinctPowers d k := by
    rcases small with a | rfl
    · exact h1 k hk E (fun d hd => hD d (sub hd)) hw' a hg'
    · exact h2 k hk
  exact hE.mono (fun _ hn => lift sub hn)

end OMA.R_Erdos124_erdos124_ne_zero_R3
