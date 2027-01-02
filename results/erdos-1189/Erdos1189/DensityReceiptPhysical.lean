module
public import Erdos1189.DensityProfile
public import Erdos1189.DensityPhysicalChoices
public import Erdos1189.DensitySynchronizedRate
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- Preserve the true tuple roster by a finite equivalence. No tuple
is dropped or merged in the finite count receipt. -/
noncomputable def density_receipt_of_tuple_count {T:Type*} [Fintype T] (x k M:ℕ) (δ:ℝ)
    (v u:T→ℕ) (ξ:ℝ) (hξ:0≤ξ) (hξ1:ξ≤1)
    (hUV:∀ i,u i≤v i) (hSync:∀ i,|(u i:ℝ)-ξ*(v i:ℝ)|≤1)
    (hB:|(∑ i:T,(v i:ℝ))/(x:ℝ)-(1-Real.log 2)|≤δ)
    (hN:(Fintype.card T:ℝ)/(x:ℝ)≤δ)
    (hSize:|(∑ i:T,(u i:ℝ))/(x:ℝ)-(k:ℝ)/(x:ℝ)|≤δ)
    (hCount:(∏ i:T,(v i).choose (u i))≤M) : DensityCountReceipt x k M δ := by
  let E:=Fintype.equivFin T
  refine ⟨Fintype.card T,v∘E.symm,u∘E.symm,ξ,hξ,hξ1,
    fun i=>hUV (E.symm i),fun i=>hSync (E.symm i),?_,hN,?_,?_⟩
  · have he:(∑ i:Fin (Fintype.card T),(v (E.symm i):ℝ))=∑ i:T,(v i:ℝ):=
      Fintype.sum_equiv E.symm _ _ (fun _=>rfl)
    change |(∑ i:Fin (Fintype.card T),(v (E.symm i):ℝ))/(x:ℝ)-(1-Real.log 2)|≤δ
    rw [he];exact hB
  · have he:(∑ i:Fin (Fintype.card T),(u (E.symm i):ℝ))=∑ i:T,(u i:ℝ):=
      Fintype.sum_equiv E.symm _ _ (fun _=>rfl)
    change |(∑ i:Fin (Fintype.card T),(u (E.symm i):ℝ))/(x:ℝ)-(k:ℝ)/(x:ℝ)|≤δ
    rw [he];exact hSize
  · have he:(∏ i:Fin (Fintype.card T),(v (E.symm i)).choose (u (E.symm i)))=
      ∏ i:T,(v i).choose (u i):=Fintype.prod_equiv E.symm _ _ (fun _=>rfl)
    change (∏ i:Fin (Fintype.card T),(v (E.symm i)).choose (u (E.symm i)))≤M
    rw [he];exact hCount

end Erdos1189
