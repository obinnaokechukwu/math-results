module
public import Erdos1189.FiniteProductMass
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Finite weighted sum in (avoid). The multiplicity bound counts labelled
remaining patterns of one exact free support; the powerset identity
sums all such supports containing the specified free prime. -/
theorem free_support_weight_bound {P R:Type*} [DecidableEq P] [DecidableEq R]
    (F:Finset P) (p:P) (A:Finset R) (E:R → Finset P)
    (w:P → ℝ) (hw:∀ q,0≤w q) (M:ℝ) (hM:0≤M)
    (hE:∀ r∈A,E r⊆F ∧ p∈E r)
    (hm:∀ S⊆F,p∈S → (((A.filter fun r=>E r=S).card):ℝ)≤M) :
    (∑ r∈A,∏ q∈E r,w q)≤
      M*w p*∏ q∈F.erase p,(1+w q) := by
  classical
  let g:R → Finset P:=fun r=>(E r).erase p
  let T:Finset (Finset P):=(F.erase p).powerset
  have hmap:∀ r∈A,g r∈T := by
    intro r hr
    apply Finset.mem_powerset.mpr
    intro q hq
    have he:=Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨he.1,(hE r hr).1 he.2⟩
  have hfiber (S:Finset P) (hS:S∈T):
      A.filter (fun r=>g r=S)=A.filter (fun r=>E r=insert p S) := by
    have hp:p∉S:=fun hp=>Finset.notMem_erase p F (Finset.mem_powerset.mp hS hp)
    ext r
    simp only [Finset.mem_filter]
    refine and_congr_right (fun hr=>?_ )
    constructor
    · intro h
      rw [←h]
      exact (Finset.insert_erase ((hE r hr).2)).symm
    · intro h
      unfold g
      rw [h,Finset.erase_insert hp]
  have hpF : p∈F ∨ A=∅ := by
    by_cases h:A.Nonempty
    · obtain ⟨r,hr⟩:=h
      exact Or.inl ((hE r hr).1 (hE r hr).2)
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp h)
  rcases hpF with hpF|hA
  · have hrow (S:Finset P) (hS:S∈T):
        (∑ r∈A.filter (fun r=>g r=S),∏ q∈E r,w q)≤
          M*(w p*∏ q∈S,w q) := by
      have hp:p∉S:=fun hp=>Finset.notMem_erase p F (Finset.mem_powerset.mp hS hp)
      have he:insert p S⊆F:=by
        intro q hq
        rcases Finset.mem_insert.mp hq with hq|hq
        · subst q; exact hpF
        · exact Finset.erase_subset _ _ (Finset.mem_powerset.mp hS hq)
      rw [hfiber S hS]
      calc
        _ = ∑ _r∈A.filter (fun r=>E r=insert p S),w p*∏ q∈S,w q := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [(Finset.mem_filter.mp hr).2,Finset.prod_insert hp]
        _ = ((A.filter (fun r=>E r=insert p S)).card:ℝ)*(w p*∏ q∈S,w q) := by
          simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (hm _ he (Finset.mem_insert_self _ _)) (mul_nonneg (hw p) (Finset.prod_nonneg (fun q _=>hw q)))
    calc
      _ = ∑ S∈T,∑ r∈A.filter (fun r=>g r=S),∏ q∈E r,w q :=
        (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ S∈T,M*(w p*∏ q∈S,w q) :=
        Finset.sum_le_sum hrow
      _ = M*w p*∏ q∈F.erase p,(1+w q) := by
        simp only [←mul_assoc,←Finset.mul_sum,T,←Finset.prod_one_add]
  · rw [hA,Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hM (hw p)) (Finset.prod_nonneg (fun q _=>by have :=hw q;positivity))

end Erdos1189
