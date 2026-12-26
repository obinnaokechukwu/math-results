module
public import SharpSparseBases.PrescribedBudgetLowerLimit
public import SharpSparseBases.PrescribedBudgetUpper
public import SharpSparseBases.SolvedGridBridge

/-! Literal floor-sqrt Latin-square column capacity example from the
prescribed-budget corollary. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

noncomputable def squareColumnRaw (a N : ℝ) : ℝ := N^((1:ℝ)/2)/(log N)^a
noncomputable def squareColumnCap (a N : ℝ) : ℕ := ⌊squareColumnRaw a N⌋₊

/-- The literal floored square-root target and column capacities satisfy
the exact printed prescribed range. The λ/loglog N ratio is 1+a. -/
theorem square_budget_range (a : ℝ) (ha : 1≤a) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    BudgetRange (d:=0) N (fun n=>(criticalTargets 2 (N n):ℝ))
      (fun _ n=>(squareColumnCap a (N n):ℝ)) ∧
    Tendsto (fun n=>budgetLambda (d:=0) (N n) (criticalTargets 2 (N n))
      (fun _=>squareColumnCap a (N n))/log (log (N n))) atTop (𝓝 (1+a)) := by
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
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hN
  have hLL : Tendsto (fun n=>log (L n)) atTop atTop := tendsto_log_atTop.comp hL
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
  have hratio : Tendsto (fun n=>lam n/log (L n)) atTop (𝓝 (1+a)) := by
    have H := ((tendsto_const_nhds (x:=(1+a))).sub (hmLog.div_atTop hLL)).sub (htLog.div_atTop hLL)
    simp only [sub_zero] at H
    apply H.congr'
    filter_upwards [hEq,hLL.eventually_gt_atTop 0] with n hn hl
    rw [hn,sub_div,sub_div,mul_div_cancel_right₀ _ hl.ne']
  have hpos : 0<1+a := by linarith
  have hlam : Tendsto lam atTop atTop := by
    apply (hratio.pos_mul_atTop hpos hLL).congr'
    filter_upwards [hLL.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hLLsmall := (LogScale.log hN).2
  have hlamsmall : Tendsto (fun n=>lam n/L n) atTop (𝓝 0) := by
    have hh := hratio.mul hLLsmall
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hLL.eventually_gt_atTop 0] with n hn
    change lam n/log (L n)*(log (L n)/L n)=_
    field_simp [hn.ne']
  have hpow : Tendsto (fun n=>(L n)^(1-a)/lam n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hlam : Tendsto (fun n=>(1:ℝ)/lam n) atTop (𝓝 0))
    · filter_upwards [hL.eventually_gt_atTop 0,hlam.eventually_gt_atTop 0] with n hL hl
      exact div_nonneg (rpow_nonneg hL.le _) hl.le
    · filter_upwards [hL.eventually_ge_atTop 1,hlam.eventually_gt_atTop 0] with n hL hl
      apply div_le_div_of_nonneg_right _ hl.le
      exact (rpow_le_rpow_of_exponent_le hL (show 1-a≤0 by linarith)).trans_eq (rpow_zero _)
  have hcapSmall : Tendsto (fun n=>t n/(m n*lam n/L n)) atTop (𝓝 0) := by
    have hh := (htRatio.div hmRatio (by norm_num)).mul hpow
    simp only [div_self (show (1:ℝ)≠0 by norm_num),mul_zero] at hh
    apply hh.congr'
    filter_upwards [hR.1,hF.1,hm.1,hlam.eventually_gt_atTop 0,hL.eventually_gt_atTop 0] with n hr hf hm hl hLp
    change (t n/F n)/(m n/R n)*((L n)^(1-a)/lam n)=t n/(m n*lam n/L n)
    have hFid : F n=R n/(L n)^a := rfl
    rw [hFid,show (L n)^(1-a)=L n/(L n)^a by rw [rpow_sub hLp,rpow_one]]
    field_simp [hr.ne',hf.ne',hm.ne',hl.ne',(rpow_pos_of_pos hLp _).ne']
  refine ⟨⟨hN,hm,fun _=>ht.1,hlam,hlamsmall,?_⟩,hratio⟩
  simpa [lam,m,t,Fin.sum_univ_one] using hcapSmall

/-- Exact leading row scale for the concrete capacity. -/
theorem square_budget_row_constant (a : ℝ) (ha : 1≤a) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n=> (2:ℝ)*criticalTargets 2 (N n)*
      budgetLambda (d:=0) (N n) (criticalTargets 2 (N n)) (fun _=>squareColumnCap a (N n))/log (N n)/
      ((N n)^((1:ℝ)/2)*log (log (N n))/log (N n))) atTop (𝓝 (2*(1+a))) := by
  have H := (square_budget_range a ha N hN).2
  have hR : Tendsto (fun n=>(N n)^((1:ℝ)/2)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp hN
  have hm : Tendsto (fun n=>(criticalTargets 2 (N n):ℝ)/(N n)^((1:ℝ)/2)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hR
  have hh := (hm.mul H).const_mul 2
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [hN.eventually_gt_atTop 1,(tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with n hn hl
  have hNp : 0<N n := by linarith
  have hlp : 0<log (N n) := log_pos hn
  have hll : 0<log (log (N n)) := log_pos hl
  field_simp [(rpow_pos_of_pos hNp (1/2:ℝ)).ne',hlp.ne',hll.ne']

end SharpSparseBases.WeightedAsymptotic
