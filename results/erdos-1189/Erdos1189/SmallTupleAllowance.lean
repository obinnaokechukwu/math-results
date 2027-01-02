module
public import Erdos1189.GlobalSmallPatternProbability
public import Erdos1189.TestCandidateRoster
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Product of actual small-bin agreement marginals is at most the
reciprocal of the number of small tuples. If one marginal loses half
its allowance, the entire product loses at least half. -/
theorem small_tuple_allowance {I:Type*} [DecidableEq I] (B:Finset I)
    (n:I → ℕ) (_hn:∀ i∈B,0<n i) (M:I → ℝ)
    (hm:∀ i∈B,0≤M i) (hM:∀ i∈B,M i≤1/(n i:ℝ)) :
    (∏ i∈B,M i)≤1/((∏ i∈B,n i:ℕ):ℝ) ∧
    ∀ j∈B,M j≤1/(2*(n j:ℝ)) →
      (∏ i∈B,M i)≤1/(2*((∏ i∈B,n i:ℕ):ℝ)) := by
  let f:I → ℝ:=fun i=>1/(n i:ℝ)
  have hprod (C:Finset I):
      (∏ i∈C,f i)=1/((∏ i∈C,n i:ℕ):ℝ) := by
    simp only [f,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one]
  have hbase (C:Finset I) (hC:C⊆B):
      (∏ i∈C,M i)≤∏ i∈C,f i :=
    Finset.prod_le_prod₀ (fun i hi=>hm i (hC hi)) (fun i hi=>hM i (hC hi))
  refine ⟨(hbase B (Finset.Subset.refl _)).trans_eq (hprod B),?_⟩
  intro j hj hhalf
  have hhalf':M j≤(1/2)*f j:=by
    calc
      _ ≤ _ := hhalf
      _ = _ := by unfold f;ring
  have hnon:0≤∏ i∈B.erase j,M i:=
    Finset.prod_nonneg (fun i hi=>hm i (Finset.mem_of_mem_erase hi))
  have hfnon:0≤(1/2)*f j:=by unfold f;positivity
  calc
    _ = M j*(∏ i∈B.erase j,M i) := (Finset.mul_prod_erase _ _ hj).symm
    _ ≤ (1/2)*f j*(∏ i∈B.erase j,f i) :=
      mul_le_mul hhalf' (hbase _ (Finset.erase_subset _ _)) hnon hfnon
    _ = (1/2)*(∏ i∈B,f i) := by rw [mul_assoc,Finset.mul_prod_erase _ _ hj]
    _ = _ := by rw [hprod];ring

/-- Same exact bound on the dependent actual small tuple of a
construction type, with the cardinal n(A_s) supplied by the physical
roster. -/
theorem small_type_tuple_allowance {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ i,Fintype (Q i)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (A:ConstructionType large u x) (hQ:∀ i,0<Fintype.card (Q i))
    (M:↥(smallTypeBins A) → ℝ)
    (hm:∀ i,0≤M i) (hM:∀ i,M i≤1/(Fintype.card (Q i.val):ℝ)) :
    (∏ i:(↥(smallTypeBins A)),M i)≤1/(Fintype.card (SmallTypeTuple (Q:=Q) A):ℝ) ∧
    ∀ j:(↥(smallTypeBins A)),M j≤1/(2*(Fintype.card (Q j.val):ℝ)) →
      (∏ i:(↥(smallTypeBins A)),M i)≤1/(2*(Fintype.card (SmallTypeTuple (Q:=Q) A):ℝ)) := by
  let B:=smallTypeBins A
  have h:=small_tuple_allowance (Finset.univ:Finset (↥B)) (fun i=>Fintype.card (Q i.val))
    (fun i _=>hQ i.val) M (fun i _=>hm i) (fun i _=>hM i)
  have he:Fintype.card (SmallTypeTuple (Q:=Q) A)=∏ i:(↥B),Fintype.card (Q i.val):=
    Fintype.card_pi
  rw [he]
  exact ⟨h.1,fun j=>h.2 j (Finset.mem_univ _)⟩

end Erdos1189
