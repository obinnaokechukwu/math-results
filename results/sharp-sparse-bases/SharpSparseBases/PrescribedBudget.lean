module
public import SharpSparseBases.WeightedLogScale
public import SharpSparseBases.CountingLower
import Mathlib.Tactic

/-! # Prescribed non-row capacities -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

variable {d : ℕ}
noncomputable def budgetLambda (N m : ℝ) (t : Fin (d+1)→ℝ) : ℝ :=
  Real.log (N*Real.log N/(m*∏ i,t i))
noncomputable def budgetWeight (N m : ℝ) (t : Fin (d+1)→ℝ) (i : Fin (d+1)) : ℝ :=
  m*(budgetLambda N m t)^2/(Real.log N*t i)

/-- Literal source J identity for the proposed auxiliary prices. -/
theorem budget_J_identity (N m : ℝ) (t : Fin (d+1)→ℝ)
    (hN : 1<N) (hm : 0<m) (ht : ∀ i,0<t i)
    (hlam : 0<budgetLambda N m t) :
    lowerJ (d+2) N m (∏ i,budgetWeight N m t i)=
      budgetLambda N m t+2*(d+1:ℕ)*Real.log (budgetLambda N m t) := by
  let L := Real.log N
  let lam := budgetLambda N m t
  have hL : 0<L := Real.log_pos hN
  have hlam0 : 0<lam := hlam
  have hprod : 0<∏ i,t i := Finset.prod_pos (fun i _=>ht i)
  have hW (i : Fin (d+1)) : 0<budgetWeight N m t i := by unfold budgetWeight; exact div_pos (mul_pos hm (sq_pos_of_pos hlam)) (mul_pos hL (ht _))
  rw [lowerJ_log_identity _ hN hm (Finset.prod_pos (fun i _=>hW i))]
  rw [Real.log_prod (fun i _=>(hW i).ne')]
  have he (i : Fin (d+1)) : Real.log (budgetWeight N m t i)=
      Real.log m+2*Real.log lam-Real.log L-Real.log (t i) := by
    unfold budgetWeight
    change Real.log (m*lam^2/(L*t i))=_
    rw [Real.log_div (mul_ne_zero hm.ne' (pow_ne_zero _ hlam0.ne')) (mul_ne_zero hL.ne' (ht i).ne'),Real.log_mul hm.ne' (pow_ne_zero _ hlam0.ne'),
      Real.log_mul hL.ne' (ht i).ne',Real.log_pow]
    ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hlam' : lam=Real.log N+Real.log L-Real.log m-∑ i,Real.log (t i) := by
    unfold lam budgetLambda
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (show N≠0 by linarith) hL.ne',
      Real.log_mul hm.ne' hprod.ne',Real.log_prod (fun i _=>(ht i).ne')]
    ring
  change _=lam+2*(d+1:ℕ)*Real.log lam
  dsimp [L] at *
  push_cast
  nlinarith only [hlam']

/-- A total weighted cost at the source scale enforces all literal
list caps once lam is sufficiently large compared with J/lam. -/
theorem budget_capacity_of_weighted_cost (N m J K : ℝ) (t : Fin (d+1)→ℝ)
    (hN : 1<N) (hm : 0<m) (ht : ∀ i,0<t i)
    (hlam : 0<budgetLambda N m t) {sizes : Fin (d+1)→ℝ}
    (hsize : ∀ i,0≤sizes i)
    (hcost : ∑ i,budgetWeight N m t i*sizes i≤K*m*J/Real.log N)
    (hcap : K*J≤(budgetLambda N m t)^2) :
    ∀ i,sizes i≤t i := by
  intro i
  have hL : 0<Real.log N := Real.log_pos hN
  have hp : 0<budgetWeight N m t i := by unfold budgetWeight; exact div_pos (mul_pos hm (sq_pos_of_pos hlam)) (mul_pos hL (ht _))
  have hh : budgetWeight N m t i*sizes i≤∑ i,budgetWeight N m t i*sizes i :=
    Finset.single_le_sum (fun j _=>mul_nonneg (by unfold budgetWeight; exact (div_pos (mul_pos hm (sq_pos_of_pos hlam)) (mul_pos hL (ht _))).le) (hsize j)) (Finset.mem_univ i)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    _ ≤ K*m*J/Real.log N := hh.trans hcost
    _ ≤ m*(budgetLambda N m t)^2/Real.log N := by
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith only [mul_le_mul_of_nonneg_left hcap hm.le]
    _ = _ := by unfold budgetWeight; field_simp [(ht i).ne',hL.ne']

end SharpSparseBases.WeightedAsymptotic
