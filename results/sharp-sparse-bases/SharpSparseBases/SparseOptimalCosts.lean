module
public import SharpSparseBases.SparseBoxConsequences

/-! # Actual optimal and worst-case finite list costs. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
open scoped BigOperators Pointwise
universe u v

noncomputable def minCost (P : ℕ→Prop) : ℕ := by
  classical exact if h : ∃ q,P q then Nat.find h else 0

theorem minCost_attained {P : ℕ→Prop} (h : ∃ q,P q) : P (minCost P) := by
  classical
  simpa [minCost,h] using Nat.find_spec h

theorem minCost_le {P : ℕ→Prop} {q : ℕ} (hq : P q) : minCost P≤q := by
  classical
  have h : ∃ n,P n := ⟨q,hq⟩
  simpa [minCost,h] using Nat.find_min' h hq

/-- Literal box optimum, not a relaxation. Existence verified separately. -/
noncomputable def boxMin {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) : ℕ :=
  minCost (fun q=>∃ B : Box (fun _ : Fin h=>G),Covers T B S ∧ unitCost B=q)

noncomputable def commonMin {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) : ℕ :=
  minCost (fun q=>∃ B : Finset G,Covers T (commonBox B) S ∧ B.card=q)

theorem boxMin_attained {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A)
    (hcov : ∃ B : Box (fun _ : Fin h=>G),Covers T B S) :
    ∃ B : Box (fun _ : Fin h=>G),Covers T B S ∧ unitCost B=boxMin T S := by
  obtain ⟨B,hB⟩ := hcov
  unfold boxMin
  exact minCost_attained (P:=fun q=>∃ B : Box (fun _ : Fin h=>G),Covers T B S ∧ unitCost B=q) ⟨unitCost B,B,hB,rfl⟩

theorem commonMin_attained {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A)
    (hcov : ∃ B : Finset G,Covers T (commonBox B) S) :
    ∃ B : Finset G,Covers T (commonBox B) S ∧ B.card=commonMin T S := by
  obtain ⟨B,hB⟩ := hcov
  unfold commonMin
  exact minCost_attained (P:=fun q=>∃ B : Finset G,Covers T (commonBox B) S ∧ B.card=q) ⟨B.card,B,hB,rfl⟩

theorem boxMin_le {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) (B : Box (fun _ : Fin h=>G))
    (hcov : Covers T B S) : boxMin T S≤unitCost B :=
  minCost_le ⟨B,hcov,rfl⟩

theorem commonMin_le {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) (B : Finset G)
    (hcov : Covers T (commonBox B) S) : commonMin T S≤B.card :=
  minCost_le ⟨B,hcov,rfl⟩

/-- A cover by any actual Cartesian box gives a common list via paid union. -/
theorem box_to_common {h : ℕ} {G A : Type u} [DecidableEq G] [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) (B : Box (fun _ : Fin h=>G))
    (hcov : Covers T B S) :
    ∃ C : Finset G,Covers T (commonBox C) S ∧ C.card≤unitCost B := by
  classical
  let C := Finset.univ.biUnion B
  refine ⟨C,?_,?_⟩
  · intro a ha
    obtain ⟨t,ht,he⟩ := (mem_outputs T B a).mp (hcov ha)
    exact (mem_outputs T (commonBox C) a).mpr ⟨t,fun i=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht i⟩,he⟩
  · exact Finset.card_biUnion_le

/-- Full Latin table every symbol is an admissible output; all-axis full
lists certify feasibility. -/
theorem fullLatin_cover {h : ℕ} (hh : 0<h) {G A : Type u} [Fintype G] [Nonempty G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin h=>G) A) (S : Finset A) :
    Covers T.map (commonBox Finset.univ) S := by
  classical
  intro a _
  let t : Fin h→G := fun _=>Classical.choice inferInstance
  let i : Fin h := ⟨0,hh⟩
  obtain ⟨x,hx⟩ := (T.coordinate_bijective i t).2 a
  exact (mem_outputs T.map (commonBox Finset.univ) a).mpr
    ⟨Function.update t i x,fun _=>Finset.mem_univ _,hx⟩

/-- Worst cost over actual target sets of cardinal exactly m. -/
noncomputable def worstCosts {A : Type u} [Fintype A] (m : ℕ)
    (cost : Finset A→ℕ) : ℕ :=
  (mSubsets A m).sup cost

theorem worstCosts_le {A : Type u} [Fintype A] (m : ℕ) (cost : Finset A→ℕ)
    (q : ℕ) (hq : ∀ S : Finset A,S.card=m→cost S≤q) : worstCosts m cost≤q := by
  apply Finset.sup_le
  intro S hS
  exact hq S (mem_mSubsets.mp hS)

theorem le_worstCosts {A : Type u} [Fintype A] (m : ℕ) (cost : Finset A→ℕ)
    (S : Finset A) (hS : S.card=m) : cost S≤worstCosts m cost :=
  Finset.le_sup (mem_mSubsets.mpr hS)

theorem uniformProbability_mono_event {A : Type u} [Fintype A] (m : ℕ)
    {E F : Finset A→Prop} (h : ∀ S,E S→F S) :
    uniformProbability A m E≤uniformProbability A m F := by
  classical
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show (mSubsets A m).filter E⊆(mSubsets A m).filter F by
    intro S hS; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,h S (Finset.mem_filter.mp hS).2⟩)

theorem uniformProbability_compl_event {A : Type u} [Fintype A] (m : ℕ)
    (hm : m≤Fintype.card A) (E : Finset A→Prop) :
    uniformProbability A m (fun S=>¬E S)=1-uniformProbability A m E := by
  classical
  unfold uniformProbability
  let C := mSubsets A m
  let U := @Finset.filter (Finset A) E (fun _=>Classical.propDecidable _) C
  let V := @Finset.filter (Finset A) (fun S=>¬E S) (fun _=>Classical.propDecidable _) C
  change (V.card:ℝ)/C.card=1-(U.card:ℝ)/C.card
  have hpos : 0<(C.card:ℝ) := by unfold C;rw [card_mSubsets];exact_mod_cast Nat.choose_pos hm
  have hdis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro S hU hV
    exact ((@Finset.mem_filter (Finset A) (fun S=>¬E S) (fun _=>Classical.propDecidable _) C S).mp hV).2 ((Finset.mem_filter.mp hU).2)
  have huni : U∪V=C := by
    ext S
    simp only [U,V,Finset.mem_union,Finset.mem_filter]
    tauto
  have hcard : U.card+V.card=C.card := by rw [←Finset.card_union_of_disjoint hdis,huni]
  have hc : (U.card:ℝ)+(V.card:ℝ)=C.card := by exact_mod_cast hcard
  field_simp [hpos.ne']
  linarith

theorem uniformProbability_mono_on_mSubsets {A : Type u} [Fintype A] (m : ℕ)
    {E F : Finset A→Prop} (h : ∀ S,S.card=m→E S→F S) :
    uniformProbability A m E≤uniformProbability A m F := by
  classical
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show (mSubsets A m).filter E⊆(mSubsets A m).filter F by
    intro S hS
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1,
      h S (mem_mSubsets.mp (Finset.mem_filter.mp hS).1) (Finset.mem_filter.mp hS).2⟩)

end SharpSparseBases
