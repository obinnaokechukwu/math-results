module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

namespace TuranConvex

/-- Moving one unit of exponent from i to j preserves total degree
and gives exactly the monomial in the rotation derivative. This includes
the boundary case of exponent one, with no division by a coordinate. -/
public theorem finite_monomial_exponent_transfer
    (d : ℕ) (a : Fin d→ℕ) (x : Fin d→ℝ)
    (i j : Fin d) (_hij : i≠j) (hi : 0<a i) :
    let b := Function.update a i (a i-1)
    let c := Function.update b j (b j+1)
    (∑ k,c k)=(∑ k,a k) ∧
    (∏ k∈Finset.univ.erase i, (x k)^(a k))*(x i)^(a i-1)*x j = ∏ k,(x k)^(c k) := by
  classical
  intro b c
  have hBii : b i=a i-1 := Function.update_self _ _ _
  have hCjj : c j=b j+1 := Function.update_self _ _ _
  have hBs : (∑ k∈Finset.univ.erase i,b k)=∑ k∈Finset.univ.erase i,a k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have hCs : (∑ k∈Finset.univ.erase j,c k)=∑ k∈Finset.univ.erase j,b k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have hbAdd := Finset.sum_erase_add Finset.univ b (Finset.mem_univ i)
  have haAdd := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  have hcAdd := Finset.sum_erase_add Finset.univ c (Finset.mem_univ j)
  have hbJ := Finset.sum_erase_add Finset.univ b (Finset.mem_univ j)
  have hB : (∑ k,b k)+1=∑ k,a k := by
    rw [← hbAdd,hBs,hBii,add_assoc,Nat.sub_add_cancel (Nat.succ_le_iff.mpr hi)]
    exact haAdd
  have hC : (∑ k,c k)=(∑ k,b k)+1 := by
    rw [← hcAdd,hCs,hCjj,← add_assoc,hbJ]
  have hBp : (∏ k∈Finset.univ.erase i,(x k)^(a k)) =
      ∏ k∈Finset.univ.erase i,(x k)^(b k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [show b k=a k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
  have hCp : (∏ k∈Finset.univ.erase j,(x k)^(b k)) =
      ∏ k∈Finset.univ.erase j,(x k)^(c k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [show c k=b k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
  refine ⟨hC.trans hB,?_⟩
  calc
    _ = (∏ k,(x k)^(b k))*x j := by
      rw [hBp,← hBii,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    _ = ((∏ k∈Finset.univ.erase j,(x k)^(b k))*(x j)^(b j))*x j := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    _ = (∏ k∈Finset.univ.erase j,(x k)^(c k))*(x j)^(c j) := by
      rw [hCp,hCjj,pow_succ,mul_assoc]
    _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ j)

end TuranConvex
