module
public import SharpSparseBases.Tables
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The actual uniform-subset union bound of Section 2. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u v
variable {h : ℕ}

def mSubsets (A : Type u) [Fintype A] (m : ℕ) : Finset (Finset A) :=
  Finset.univ.powersetCard m

@[simp] theorem mem_mSubsets {A : Type u} [Fintype A] {m : ℕ} {S : Finset A} :
    S∈mSubsets A m ↔ S.card=m := by simp [mSubsets]

@[simp] theorem card_mSubsets (A : Type u) [Fintype A] (m : ℕ) :
    (mSubsets A m).card=(Fintype.card A).choose m := by simp [mSubsets,Finset.card_powersetCard]

/-- Probability of an actual event under the uniform law on all m-subsets.
No ordered sampling or independence substitute is used. -/
noncomputable def uniformProbability (A : Type u) [Fintype A] (m : ℕ)
    (E : Finset A → Prop) : ℝ := by
  classical
  exact (@Finset.filter (Finset A) E (fun _ ↦ Classical.propDecidable _) (mSubsets A m)).card / ((mSubsets A m).card:ℝ)

/-- Exact ratio for the event that all requested symbols are outputs. -/
theorem uniformProbability_subset {A : Type u} [Fintype A] (m : ℕ) (O : Finset A) :
    uniformProbability A m (fun S ↦ S⊆O)=
      (O.card.choose m : ℝ)/((Fintype.card A).choose m : ℝ) := by
  classical
  have he : @Finset.filter (Finset A) (fun S ↦ S⊆O) (fun _ ↦ Classical.propDecidable _) (mSubsets A m)=O.powersetCard m := by
    ext S
    simp [Finset.mem_powersetCard,and_comm]
  rw [uniformProbability,he,Finset.card_powersetCard,card_mSubsets]

/-- Sampling without replacement only decreases the containment probability. -/
theorem choose_ratio_le_power {t N m : ℕ} (hN : 0<N) (ht : t≤N) (hm : m≤N) :
    (t.choose m:ℝ)/(N.choose m:ℝ)≤((t:ℝ)/N)^m := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hCp : 0<(N.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hf : 0<(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hs (i : ℕ) (hi : i∈Finset.range m) :
      ((t-i:ℕ):ℝ)*(N:ℝ)≤(t:ℝ)*((N-i:ℕ):ℝ) := by
    have hiN : i≤N := (Finset.mem_range.mp hi).le.trans hm
    by_cases hit : i≤t
    · push_cast [Nat.cast_sub hit,Nat.cast_sub hiN]
      have hti : (t:ℝ)≤(N:ℝ) := by exact_mod_cast ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hti) (Nat.cast_nonneg i : 0≤(i:ℝ))]
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_mul]
      positivity
  have hprod : (t.descFactorial m:ℝ)*(N:ℝ)^m ≤ (t:ℝ)^m*(N.descFactorial m:ℝ) := by
    simp only [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    calc
      _ = ∏ i∈Finset.range m, ((t-i:ℕ):ℝ)*(N:ℝ) := by
        rw [Finset.prod_mul_distrib];simp
      _ ≤ ∏ i∈Finset.range m, (t:ℝ)*((N-i:ℕ):ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hs
      _ = _ := by rw [Finset.prod_mul_distrib];simp
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul] at hprod
  have hclean : (t.choose m:ℝ)*(N:ℝ)^m ≤ (t:ℝ)^m*(N.choose m:ℝ) :=
    le_of_mul_le_mul_left (by simpa only [mul_assoc,mul_left_comm, mul_comm] using hprod) hf
  apply (div_le_iff₀ hCp).mpr
  rw [div_pow,div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hNp m)).mpr hclean

theorem uniformProbability_subset_le {A : Type u} [Fintype A] [Nonempty A]
    {m : ℕ} (hm : m≤Fintype.card A) (O : Finset A) :
    uniformProbability A m (fun S ↦ S⊆O)≤((O.card:ℝ)/Fintype.card A)^m := by
  rw [uniformProbability_subset]
  exact choose_ratio_le_power Fintype.card_pos (Finset.card_le_univ _) hm

/-- Union over a literal finite collection of candidate outputs. -/
theorem uniformProbability_union_le {A : Type u} [Fintype A] [Nonempty A]
    {I : Type v} (C : Finset I) (O : I→Finset A) {m : ℕ} (hm : m≤Fintype.card A)
    {b : ℝ} (_hb : 0≤b) (hO : ∀ i∈C,(O i).card≤b) :
    uniformProbability A m (fun S ↦ ∃ i∈C,S⊆O i) ≤
      (C.card:ℝ)*(b/Fintype.card A)^m := by
  classical
  let D := @Finset.filter (Finset A) (fun S ↦ ∃ i∈C,S⊆O i) (fun _ ↦ Classical.propDecidable _) (mSubsets A m)
  have hd : D ⊆ C.biUnion (fun i ↦ (O i).powersetCard m) := by
    intro S hS
    simp only [D,Finset.mem_filter] at hS
    obtain ⟨hcard,i,hi,hsub⟩ := hS
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_powersetCard.mpr ⟨hsub,mem_mSubsets.mp hcard⟩⟩
  have hD : D.card≤∑ i∈C,(O i).card.choose m := by
    refine (Finset.card_le_card hd).trans ?_
    simpa only [Finset.card_powersetCard] using Finset.card_biUnion_le
      (s:=C) (t:=fun i ↦ (O i).powersetCard m)
  have hN : 0<(Fintype.card A:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  have hden : 0<((mSubsets A m).card:ℝ) := by
    rw [card_mSubsets];exact_mod_cast Nat.choose_pos hm
  unfold uniformProbability
  change (D.card:ℝ)/((mSubsets A m).card:ℝ) ≤ _
  calc
    _ ≤ (∑ i∈C,((O i).card.choose m:ℝ))/((mSubsets A m).card:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hD) hden.le
    _ = ∑ i∈C,((O i).card.choose m:ℝ)/((mSubsets A m).card:ℝ) := by simp [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ ∑ _i∈C,(b/Fintype.card A)^m := by
      apply Finset.sum_le_sum
      intro i hi
      rw [card_mSubsets]
      refine (choose_ratio_le_power Fintype.card_pos (Finset.card_le_univ _) hm).trans ?_
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hO i hi) hN.le) _
    _ = _ := by simp [nsmul_eq_mul]

/-- All possible finite lists with at most q members. -/
noncomputable def smallLists (A : Type u) [Fintype A] (q : ℕ) : Finset (Finset A) := by
  classical
  exact Finset.univ.powerset.filter (fun B ↦ B.card≤q)

@[simp] theorem mem_smallLists {A : Type u} [Fintype A] {q : ℕ} {B : Finset A} :
    B∈smallLists A q ↔ B.card≤q := by
  classical
  simp [smallLists]

theorem card_smallLists_le_sum (A : Type u) [Fintype A] (q : ℕ) :
    (smallLists A q).card≤∑ j∈Finset.range (q+1),(Fintype.card A).choose j := by
  classical
  have h : smallLists A q ⊆ (Finset.range (q+1)).biUnion
      (fun j ↦ mSubsets A j) := by
    intro B hB
    exact Finset.mem_biUnion.mpr ⟨B.card,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_smallLists.mp hB)), mem_mSubsets.mpr rfl⟩
  have hcard := Finset.card_biUnion_le (s:=Finset.range (q+1)) (t:=fun j ↦ mSubsets A j)
  exact (Finset.card_le_card h).trans (by simpa using hcard)

/-- The source's tagged-input count (Mathlib proves a slightly sharper
binomial-sum estimate without the q+1 prefactor). -/
theorem card_smallLists_le_exp (A : Type u) [Fintype A] {q : ℕ} (hq : q≤Fintype.card A) :
    ((smallLists A q).card:ℝ)≤(Real.exp 1*(Fintype.card A:ℝ)/q)^q := by
  have h := Real.sum_choose_le_exp_pow hq
  have he : Real.exp 1 / (q:ℝ) * (Fintype.card A:ℝ)=Real.exp 1*(Fintype.card A:ℝ)/q := by ring
  rw [he] at h
  exact (show ((smallLists A q).card:ℝ)≤∑ j∈Finset.range (q+1),((Fintype.card A).choose j:ℝ) by
    exact_mod_cast card_smallLists_le_sum A q).trans h

noncomputable def smallBoxes {α : Fin h→Type u} [∀ i,Fintype (α i)]
    (w : Fin h→ℝ) (q : ℕ) : Finset (Box α) := by
  classical
  exact Finset.univ.filter (fun B ↦ weightedCost w B≤q)

@[simp] theorem mem_smallBoxes {α : Fin h→Type u} [∀ i,Fintype (α i)]
    {w : Fin h→ℝ} {q : ℕ} {B : Box α} :
    B∈smallBoxes w q ↔ weightedCost w B≤q := by
  classical
  simp [smallBoxes]

theorem card_smallBoxes_le {α : Fin h→Type u} [∀ i,Fintype (α i)]
    (w : Fin h→ℝ) (hw : ∀ i,1≤w i) (q : ℕ) :
    (smallBoxes w q : Finset (Box α)).card≤(smallLists (Sigma α) q).card := by
  classical
  have hsub : (smallBoxes w q : Finset (Box α)).image taggedBox ⊆ smallLists (Sigma α) q := by
    intro C hC
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hC
    apply mem_smallLists.mpr
    rw [card_taggedBox]
    exact_mod_cast (unitCost_le_weightedCost w hw B).trans (mem_smallBoxes.mp hB)
  rw [←Finset.card_image_of_injective (smallBoxes w q) taggedBox_injective]
  exact Finset.card_le_card hsub


/-- The exact finite first inequality of (2.3), for a genuine arbitrary
fixed finite table. No Latin hypothesis occurs. The harmless q≤hN range
is the one used by the manuscript asymptotic. -/
theorem weighted_box_probability_bound {α : Fin h→Type u} [∀ i,Fintype (α i)]
    {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A]
    (T : Tuple α→A) (N : ℕ) (hA : Fintype.card A=N)
    (hα : ∀ i,Fintype.card (α i)=N) (w : Fin h→ℝ) (hw : ∀ i,1≤w i)
    (m q : ℕ) (hm : m≤N) (hq : q≤h*N) :
    uniformProbability A m (fun S ↦ ∃ B : Box α, weightedCost w B≤q ∧ Covers T B S) ≤
      (q+1:ℝ)*(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/(N*(∏ i,w i)))^m := by
  classical
  let C : Finset (Box α) := smallBoxes w q
  let b : ℝ := (q:ℝ)^h/(∏ i,w i)
  have hw0 : 0<(∏ i,w i) := Finset.prod_pos (fun i _ ↦ zero_lt_one.trans_le (hw i))
  have hb : 0≤b := div_nonneg (by positivity) hw0.le
  have hO : ∀ B∈C,((outputs T B).card:ℝ)≤b := by
    intro B hB
    exact outputs_weighted_bound T w hw B (Nat.cast_nonneg q) (mem_smallBoxes.mp hB)
  have hU := uniformProbability_union_le C (outputs T) (hA.symm ▸ hm) hb hO
  have hE : (fun S ↦ ∃ B∈C,S⊆outputs T B) =
      (fun S ↦ ∃ B : Box α, weightedCost w B≤q ∧ Covers T B S) := by
    funext S
    apply propext
    simp [C,Covers]
  rw [hE] at hU
  have htag : Fintype.card (Sigma α)=h*N := by
    simp [Fintype.card_sigma,hα]
  have hc : (C.card:ℝ)≤(Real.exp 1*(h:ℝ)*N/q)^q := by
    have hcount := card_smallLists_le_exp (Sigma α) (htag.symm ▸ hq)
    rw [htag,Nat.cast_mul] at hcount
    have he : Real.exp 1*((h:ℝ)*N)/q=Real.exp 1*(h:ℝ)*N/q := by ring
    rw [he] at hcount
    exact (show (C.card:ℝ)≤(smallLists (Sigma α) q).card by exact_mod_cast card_smallBoxes_le w hw q).trans hcount
  have hq1 : (1:ℝ)≤q+1 := by linarith [(Nat.cast_nonneg q : 0≤(q:ℝ))]
  have hN0 : 0<(N:ℝ) := by rw [←hA];exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  have he : b/(Fintype.card A:ℝ)=(q:ℝ)^h/(N*(∏ i,w i)) := by
    dsimp [b];rw [hA];field_simp [hw0.ne',hN0.ne']
  rw [he] at hU
  calc
    _ ≤ (C.card:ℝ)*((q:ℝ)^h/(N*(∏ i,w i)))^m := hU
    _ ≤ (Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/(N*(∏ i,w i)))^m :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      simpa only [mul_assoc] using le_mul_of_one_le_left (show 0≤(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/(N*(∏ i,w i)))^m by positivity) hq1

/-- Common-list event, charged once; the same manuscript bound with Π=1. -/
theorem common_list_probability_bound {A : Type u} [Fintype A] [DecidableEq A] [Nonempty A]
    (T : (Fin h→A)→A) (hh : 1≤h) (N : ℕ) (hA : Fintype.card A=N)
    (m q : ℕ) (hm : m≤N) (hq : q≤N) :
    uniformProbability A m (fun S ↦ ∃ B : Finset A,B.card≤q ∧ Covers T (commonBox B) S) ≤
      (q+1:ℝ)*(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/N)^m := by
  classical
  let C := smallLists A q
  let b : ℝ := (q:ℝ)^h
  have hO : ∀ B∈C,((outputs T (commonBox B)).card:ℝ)≤b := by
    intro B hB
    exact (by exact_mod_cast outputs_common_bound T B : ((outputs T (commonBox B)).card:ℝ)≤(B.card:ℝ)^h).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast mem_smallLists.mp hB) h)
  have hU := uniformProbability_union_le C (fun B ↦ outputs T (commonBox B)) (hA.symm ▸ hm) (by positivity : 0≤b) hO
  have hE : (fun S ↦ ∃ B∈C,S⊆outputs T (commonBox B)) =
      (fun S ↦ ∃ B : Finset A,B.card≤q ∧ Covers T (commonBox B) S) := by
    funext S;apply propext;simp [C,Covers]
  rw [hE,hA] at hU
  have hc : (C.card:ℝ)≤(Real.exp 1*(h:ℝ)*N/q)^q := by
    have h₁ := card_smallLists_le_exp A (hA.symm ▸ hq)
    rw [hA] at h₁
    refine h₁.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hhR : (1:ℝ)≤h := by exact_mod_cast hh
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
    calc
      Real.exp 1*(N:ℝ) = Real.exp 1*1*N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhR (Real.exp_pos 1).le) (Nat.cast_nonneg N)
  have hq1 : (1:ℝ)≤q+1 := by linarith [(Nat.cast_nonneg q : 0≤(q:ℝ))]
  calc
    _ ≤ (C.card:ℝ)*((q:ℝ)^h/N)^m := hU
    _ ≤ (Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/N)^m := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by rw [mul_assoc];simpa only [mul_assoc] using le_mul_of_one_le_left (show 0≤(Real.exp 1*(h:ℝ)*N/q)^q*((q:ℝ)^h/N)^m by positivity) hq1

open scoped Pointwise in
theorem group_basis_probability_bound {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hh : 1≤h) (m q : ℕ) (hm : m≤Fintype.card G) (hq : q≤Fintype.card G) :
    uniformProbability G m (fun S ↦ ∃ B : Finset G,B.card≤q ∧ S⊆B^h) ≤
      (q+1:ℝ)*(Real.exp 1*(h:ℝ)*Fintype.card G/q)^q*
        (((q:ℝ)^h)/(Fintype.card G:ℝ))^m := by
  have H := common_list_probability_bound (h:=h) (A:=G) groupProduct hh (Fintype.card G) rfl m q hm hq
  simpa [Covers,common_group_outputs_eq_pow] using H


end SharpSparseBases
