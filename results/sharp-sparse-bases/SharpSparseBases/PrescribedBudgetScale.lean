module
public import SharpSparseBases.PrescribedBudget
import Mathlib.Tactic

/-! # Prescribed-capacity source asymptotic scales -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}

def BudgetRange (N m : ℕ→ℝ) (t : Fin (d+1)→ℕ→ℝ) : Prop :=
  Tendsto N atTop atTop ∧ LogScale N m (1/(d+2:ℕ)) ∧
  (∀ i,∀ᶠ n in atTop,0<t i n) ∧
  Tendsto (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)) atTop atTop ∧
  Tendsto (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n)) atTop (𝓝 0) ∧
  Tendsto (fun n=>(∑ i,t i n)/(m n*budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n))) atTop (𝓝 0)

theorem budget_lambda_scale {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) :
    LogScale N (fun n=>budgetLambda (N n) (m n) (fun i=>t i n)) 0 := by
  obtain ⟨hN,hm,ht,hLam,hs,_⟩ := H
  apply LogScale.squeeze hN (LogScale.const hN zero_lt_one) (LogScale.log hN)
  · exact hLam.eventually_ge_atTop 1
  · filter_upwards [hs.eventually_lt_const (by norm_num : (0:ℝ)<1),hN.eventually_gt_atTop 1] with n hn hNn
    exact ((div_lt_iff₀ (Real.log_pos hNn)).mp hn).le.trans_eq (one_mul _)

theorem budget_t_product_scale {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) :
    LogScale N (fun n=>∏ i,t i n) (1-1/(d+2:ℕ)) := by
  obtain ⟨hN,hm,ht,hLam,hs,_⟩ := H
  have ht' : ∀ᶠ n in atTop,∀ i,0<t i n := Filter.eventually_all.mpr ht
  refine ⟨ht'.mono (fun n hn=>Finset.prod_pos (fun i _=>hn i)),?_⟩
  have hl := (LogScale.log hN).2
  have he := (((LogScale.self hN).2.add hl).sub hm.2).sub hs
  simp only [add_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [hN.eventually_gt_atTop 1,hm.1,ht'] with n hn hmn htn
  have hNp : 0<N n := by linarith
  have hL := Real.log_pos hn
  have hprod : 0<∏ i,t i n := Finset.prod_pos (fun i _=>htn i)
  unfold budgetLambda
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hNp.ne' hL.ne',
    Real.log_mul hmn.ne' hprod.ne']
  ring

theorem budget_t_scales {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) (i : Fin (d+1)) :
    LogScale N (t i) (1/(d+2:ℕ)) := by
  have hN := H.1
  have hm := H.2.1
  have ht := H.2.2.1
  have hsmall := H.2.2.2.2.2
  let U := fun n=>m n*budgetLambda (N n) (m n) (fun i=>t i n)/Real.log (N n)
  have hu : LogScale N U (1/(d+2:ℕ)) := by
    simpa [U] using (hm.mul (budget_lambda_scale H)).div (LogScale.log hN)
  have ht' : ∀ᶠ n in atTop,∀ i,0<t i n := Filter.eventually_all.mpr ht
  have hupper : ∀ᶠ n in atTop,∀ j,t j n≤U n := by
    filter_upwards [hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1),ht',hu.1] with n hs ht hu
    intro j
    have hh : (∑ i,t i n)≤U n := ((div_lt_iff₀ hu).mp hs).le.trans_eq (one_mul _)
    exact (Finset.single_le_sum (fun i _=>(ht i).le) (Finset.mem_univ j)).trans hh
  have hp := budget_t_product_scale H
  have hlow := hp.div (hu.pow d)
  have he : (1:ℝ)-1/(d+2:ℕ)-d*(1/(d+2:ℕ))=1/(d+2:ℕ) := by push_cast; field_simp; ring
  rw [he] at hlow
  apply LogScale.squeeze hN hlow hu
  · filter_upwards [hupper,ht',hu.1] with n hupper ht hun
    apply (div_le_iff₀ (by positivity : 0<(U n)^d)).mpr
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hb : (∏ j∈(Finset.univ : Finset (Fin (d+1))).erase i,t j n)≤(U n)^d := by
      calc
        _ ≤ ∏ _j∈(Finset.univ : Finset (Fin (d+1))).erase i,U n :=
          Finset.prod_le_prod₀ (fun j _=>(ht j).le) (fun j _=>hupper j)
        _ = _ := by simp
    nlinarith only [mul_le_mul_of_nonneg_right hb (ht i).le]
  · exact hupper.mono (fun n hn=>hn i)

theorem budget_weight_scale {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) (i : Fin (d+1)) :
    LogScale N (fun n=>budgetWeight (N n) (m n) (fun j=>t j n) i) 0 := by
  have h := (H.2.1.mul ((budget_lambda_scale H).pow 2)).div
    ((LogScale.log H.1).mul (budget_t_scales H i))
  simpa [budgetWeight] using h

theorem budget_weight_ge_one {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) :
    ∀ᶠ n in atTop,∀ i,1≤budgetWeight (N n) (m n) (fun j=>t j n) i := by
  obtain ⟨hN,hm,ht,hLam,hs,htsum⟩ := H
  have ht' : ∀ᶠ n in atTop,∀ i,0<t i n := Filter.eventually_all.mpr ht
  filter_upwards [hN.eventually_gt_atTop 1,hm.1,ht',hLam.eventually_ge_atTop 1,
      htsum.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn hmn ht hl htmax
  intro i
  let lam := budgetLambda (N n) (m n) (fun j=>t j n)
  have hL := Real.log_pos hn
  have hp : 0<m n*lam/Real.log (N n) := by unfold lam; positivity
  have hs : (∑ i,t i n)≤m n*lam/Real.log (N n) := ((div_lt_iff₀ hp).mp htmax).le.trans_eq (one_mul _)
  have hti := (Finset.single_le_sum (fun j _=>(ht j).le) (Finset.mem_univ i)).trans hs
  unfold budgetWeight
  change 1≤m n*lam^2/(Real.log (N n)*t i n)
  apply (le_div_iff₀ (mul_pos hL (ht i))).mpr
  have hh := (le_div_iff₀ hL).mp hti
  have hh' : m n*lam≤m n*lam^2 := by nlinarith only [mul_le_mul_of_nonneg_right hl (show 0≤m n*lam by positivity)]
  nlinarith only [hh,hh']

end SharpSparseBases.WeightedAsymptotic
