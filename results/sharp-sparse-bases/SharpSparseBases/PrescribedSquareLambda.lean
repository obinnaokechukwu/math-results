module
public import SharpSparseBases.PrescribedSquareExample
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

/-- Exact additive error in the printed square-capacity lambda formula. -/
theorem square_budget_lambda_additive (a : ℝ) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n=>budgetLambda (d:=0) (N n) (criticalTargets 2 (N n))
      (fun _=>squareColumnCap a (N n))-(1+a)*log (log (N n))) atTop (𝓝 0) := by
  let R (n : ℕ) := (N n)^((1:ℝ)/2)
  let L (n : ℕ) := log (N n)
  let F (n : ℕ) := squareColumnRaw a (N n)
  let m (n : ℕ) : ℝ := criticalTargets 2 (N n)
  let t (n : ℕ) : ℝ := squareColumnCap a (N n)
  let lam (n : ℕ) := budgetLambda (d:=0) (N n) (m n) (fun _=>t n)
  have hR : LogScale N R (1/2) := by simpa [R] using (LogScale.self hN).rpow (1/2)
  have hF : LogScale N F (1/2) := by
    simpa [F,squareColumnRaw,R] using hR.div ((LogScale.log hN).rpow a)
  have hRt := hR.to_atTop hN (by norm_num)
  have hFt := hF.to_atTop hN (by norm_num)
  have hm : LogScale N m (1/2) := hR.floor hN (by norm_num)
  have ht : LogScale N t (1/2) := hF.floor hN (by norm_num)
  have hmRatio : Tendsto (fun n=>m n/R n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hRt
  have htRatio : Tendsto (fun n=>t n/F n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hFt
  have hmLog : Tendsto (fun n=>log (m n/R n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuousAt_log one_ne_zero).tendsto.comp hmRatio)
  have htLog : Tendsto (fun n=>log (t n/F n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuousAt_log one_ne_zero).tendsto.comp htRatio)
  have hEq : ∀ᶠ n in atTop,lam n=(1+a)*log (L n)-log (m n/R n)-log (t n/F n) := by
    filter_upwards [hN.eventually_gt_atTop 1,hm.1,ht.1,hR.1,hF.1] with n hn hmn htn hRn hFn
    have hNp : 0<N n := by linarith
    have hLp : 0<L n := log_pos hn
    have hlogR : log (R n)=log (N n)*(1/2) := by unfold R; rw [log_rpow hNp]; ring
    have hlogF : log (F n)=log (R n)-a*log (L n) := by
      unfold F squareColumnRaw
      change log (R n/(L n)^a)=_
      rw [log_div hRn.ne' (rpow_pos_of_pos hLp _).ne',log_rpow hLp]
    unfold lam budgetLambda
    have he : (∏ _ : Fin (0+1),t n)=t n := by simp
    rw [he]
    rw [show log (N n)=L n from rfl,
      log_div (mul_ne_zero hNp.ne' hLp.ne') (mul_ne_zero hmn.ne' htn.ne'),
      log_mul hNp.ne' hLp.ne',log_mul hmn.ne' htn.ne',
      log_div hmn.ne' hRn.ne',log_div htn.ne' hFn.ne',hlogF,hlogR]
    unfold L
    ring
  have htends : Tendsto (fun n=> -log (m n/R n)-log (t n/F n)) atTop (𝓝 0) := by
    simpa only [neg_zero,sub_zero] using hmLog.neg.sub htLog
  apply htends.congr'
  filter_upwards [hEq] with n heq
  change -log (m n/R n)-log (t n/F n) = lam n-(1+a)*log (L n)
  rw [heq]
  ring

end SharpSparseBases.WeightedAsymptotic
