module
public import Erdos1189.FreeRecurrence
public import Erdos1189.SmallBinSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The variable alphabet recurrence has positive good mass, since
there are no empty remaining supports and the empty event has mass 1. -/
theorem freeGoodMass_pos {I R:Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (hm:∀ i x,0≤μ i x) (ht:∀ i,∑ x:A i,μ i x=1)
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i) (F:Finset I)
    (hn:∀ r∈T,(E r).Nonempty)
    (havoid:∀ p∈F,(∑ r∈T.filter (fun r=>p∈E r),∏ q∈E r,2*μ q (v r q))≤1)
    (B:Finset I) (hB:B⊆F) :
    0<freeGoodMass μ T E v B := by
  induction B using Finset.induction_on with
  | empty =>
    have he (z:∀ i,A i):freeGood T E v ∅ z := by
      intro r hr he
      obtain ⟨q,hq⟩:=hn r hr
      exact False.elim (Finset.notMem_empty _ (he hq))
    unfold freeGoodMass finiteEventMass
    simp only [he,ite_true]
    rw [finiteProductMass_total μ ht]
    norm_num
  | insert p B hp ih =>
    have hpos:=ih (fun q hq=>hB (Finset.mem_insert_of_mem hq))
    have hstep:=freeGoodMass_step μ hm ht T E v F havoid (insert p B) hB p (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hp] at hstep
    linarith

/-- An actual compatible free assignment exists in the physical
available alphabets. The hypothesis is precisely the local weighted
sum (avoid) on the remaining labelled supports. -/
theorem free_extension {I R:Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    {A:I → Type*} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (S:∀ i,Finset (A i)) (hs:∀ i,(S i).Nonempty)
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i)
    (hn:∀ r∈T,(E r).Nonempty)
    (havoid:∀ p:I,(∑ r∈T.filter (fun r=>p∈E r),
      ∏ q∈E r,2/((S q).card:ℝ))≤1) :
    ∃ z:(∀ i,A i),(∀ i,z i∈S i) ∧ ∀ r∈T,¬∀ q∈E r,z q=v r q := by
  let μ:∀ i,A i → ℝ:=fun i=>uniformDigitMass (S i)
  have hm:∀ i x,0≤μ i x:=fun i x=>uniformDigitMass_nonneg _ _
  have ht:∀ i,∑ x:A i,μ i x=1:=
    fun i=>uniformDigitMass_total _ (Finset.card_pos.mpr (hs i))
  have hu (i:I) (a:A i):2*μ i a≤2/((S i).card:ℝ):=by
    unfold μ uniformDigitMass
    split
    · rw [mul_one_div]
    · rw [mul_zero]
      positivity
  have hav:∀ p∈(Finset.univ:Finset I),
      (∑ r∈T.filter (fun r=>p∈E r),∏ q∈E r,2*μ q (v r q))≤1 := by
    intro p _
    exact (Finset.sum_le_sum (fun r _=>Finset.prod_le_prod₀
      (fun q _=>mul_nonneg (by norm_num) (hm _ _)) (fun q _=>hu q _))).trans (havoid p)
  have hpos:=freeGoodMass_pos μ hm ht T E v Finset.univ hn hav Finset.univ (Finset.Subset.refl _)
  have hex:∃ z:(∀ i,A i),freeGood T E v Finset.univ z ∧ 0<finiteProductMass μ z := by
    by_contra h
    have hz (z:∀ i,A i):(if freeGood T E v Finset.univ z then finiteProductMass μ z else 0)=0 := by
      by_cases hgood:freeGood T E v Finset.univ z
      · rw [ite_eq_left hgood]
        exact le_antisymm (le_of_not_gt (fun hpos=>h ⟨z,hgood,hpos⟩))
          (finiteProductMass_nonneg μ hm z)
      · rw [ite_eq_right hgood]
    unfold freeGoodMass finiteEventMass at hpos
    simp only [hz,Finset.sum_const_zero,lt_irrefl] at hpos
  obtain ⟨z,hgood,hpositive⟩:=hex
  refine ⟨z,?_,fun r hr=>hgood r hr (Finset.subset_univ _)⟩
  intro i
  by_contra hn
  have he:μ i (z i)=0:=by simp [μ,uniformDigitMass,hn]
  unfold finiteProductMass at hpositive
  rw [Finset.prod_eq_zero (Finset.mem_univ i) he] at hpositive
  exact (lt_irrefl _ hpositive)

end Erdos1189
