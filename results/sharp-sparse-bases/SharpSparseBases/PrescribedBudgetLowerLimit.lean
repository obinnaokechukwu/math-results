module
public import SharpSparseBases.PrescribedBudgetScale
public import SharpSparseBases.PrescribedBudgetLower
import Mathlib.Tactic

/-! # Literal asymptotic tagged-count lower for prescribed capacities -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
variable {d : ℕ}

noncomputable def prescribedRowRaw (N m : ℝ) (t : Fin (d+1)→ℝ) (ε : ℝ) : ℝ :=
  (1-ε)*((d+2:ℕ):ℝ)/(d+1:ℕ)*m*budgetLambda N m t/Real.log N
noncomputable def prescribedRowBudget (N m : ℝ) (t : Fin (d+1)→ℝ) (ε : ℝ) : ℕ :=
  ⌊prescribedRowRaw N m t ε⌋₊

/-- Logarithm of the manuscript's literal tagged-list count bound,
normalized by m lambda, tends to -epsilon. -/
theorem prescribed_log_count_limit {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) {ε : ℝ} (hε : ε<1) :
    let q := fun n=>(prescribedRowBudget (N n) (m n) (fun i=>t i n) ε:ℝ)
    let K := fun n=>q n+∑ i,t i n
    let lam := fun n=>budgetLambda (N n) (m n) (fun i=>t i n)
    Tendsto (fun n=>(K n*Real.log (Real.exp 1*((d+2:ℕ):ℝ)*N n/K n)+
      m n*Real.log (q n*(∏ i,t i n)/N n))/(m n*lam n)) atTop (𝓝 (-ε)) := by
  let q := fun n=>(prescribedRowBudget (N n) (m n) (fun i=>t i n) ε:ℝ)
  let K := fun n=>q n+∑ i,t i n
  let lam := fun n=>budgetLambda (N n) (m n) (fun i=>t i n)
  let U := fun n=>m n*lam n/Real.log (N n)
  let c : ℝ := (1-ε)*((d+2:ℕ):ℝ)/(d+1:ℕ)
  have hc : 0<c := by unfold c; positivity
  have hU : LogScale N U (1/(d+2:ℕ)) := by
    simpa [U,lam] using (H.2.1.mul (budget_lambda_scale H)).div (LogScale.log H.1)
  have hraw : LogScale N (fun n=>c*U n) (1/(d+2:ℕ)) := by
    simpa using (LogScale.const H.1 hc).mul hU
  have hrawtop := hraw.to_atTop H.1 (by positivity)
  have hqeq (n : ℕ) : q n=⌊c*U n⌋₊ := by unfold q prescribedRowBudget prescribedRowRaw U c lam; congr 1; ring
  have hqscale : LogScale N q (1/(d+2:ℕ)) := by
    rw [show q=(fun n=>(⌊c*U n⌋₊:ℝ)) from funext hqeq]
    exact hraw.floor H.1 (by positivity)
  have hqt := hqscale.to_atTop H.1 (by positivity)
  have hqrat : Tendsto (fun n=>q n/U n) atTop (𝓝 c) := by
    have huTop := hU.to_atTop H.1 (by positivity)
    have hlo := (tendsto_const_nhds (x:=c)).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop huTop)
    simp only [sub_zero] at hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [hU.1] with n hu
      have hh := Nat.lt_floor_add_one (c*U n)
      rw [hqeq]
      apply (le_div_iff₀ hu).mpr
      field_simp [hu.ne']
      linarith
    · filter_upwards [hU.1,hraw.1] with n hu hr
      rw [hqeq]
      exact (div_le_iff₀ hu).mpr (Nat.floor_le hr.le)
  have hKrat : Tendsto (fun n=>K n/U n) atTop (𝓝 c) := by
    have ht := hqrat.add H.2.2.2.2.2
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [] with n
    unfold K U
    ring
  have hKscale : LogScale N K (1/(d+2:ℕ)) := by
    have hu2 := (LogScale.const H.1 (show 0<c+1 by linarith)).mul hU
    apply LogScale.squeeze H.1 hqscale (by simpa using hu2)
    · filter_upwards [Filter.eventually_all.mpr H.2.2.1] with n ht
      unfold K
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>(ht i).le))
    · filter_upwards [hKrat.eventually_lt_const (show c<c+1 by linarith),hU.1] with n hn hu
      exact ((div_lt_iff₀ hu).mp hn).le
  have hlogK : Tendsto (fun n=>Real.log (Real.exp 1*((d+2:ℕ):ℝ)*N n/K n)/Real.log (N n)) atTop
      (𝓝 (1-1/(d+2:ℕ))) := by
    have ht := ((LogScale.const H.1 (show 0<Real.exp 1*((d+2:ℕ):ℝ) by positivity)).mul (LogScale.self H.1)).div hKscale
    simpa using ht.2
  have hfirst := hKrat.mul hlogK
  have hfirst' : Tendsto (fun n=>K n*Real.log (Real.exp 1*((d+2:ℕ):ℝ)*N n/K n)/(m n*lam n))
      atTop (𝓝 (1-ε)) := by
    have he : c*(1-1/(d+2:ℕ))=1-ε := by unfold c; push_cast; field_simp; ring
    rw [he] at hfirst
    apply hfirst.congr'
    filter_upwards [H.1.eventually_gt_atTop 1,H.2.1.1,H.2.2.2.1.eventually_gt_atTop 0] with n hn hm hl
    unfold U
    field_simp [hm.ne',hl.ne',(Real.log_pos hn).ne']
  have hqL : Tendsto (fun n=>q n*Real.log (N n)/m n/lam n) atTop (𝓝 c) := by
    apply hqrat.congr'
    filter_upwards [H.1.eventually_gt_atTop 1,H.2.1.1,H.2.2.2.1.eventually_gt_atTop 0] with n hn hm hl
    unfold U
    field_simp [hm.ne',hl.ne',(Real.log_pos hn).ne']
  have hloglam : Tendsto (fun n=>Real.log (lam n)/lam n) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp H.2.2.2.1
  have hcont : Tendsto (fun n=>Real.log (q n*Real.log (N n)/m n/lam n)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hqL
  have hz := (hcont.div_atTop H.2.2.2.1).add hloglam
  simp only [zero_add] at hz
  have hz' : Tendsto (fun n=>Real.log (q n*Real.log (N n)/m n)/lam n) atTop (𝓝 0) := by
    apply hz.congr'
    filter_upwards [H.1.eventually_gt_atTop 1,H.2.1.1,hqscale.1,H.2.2.2.1.eventually_gt_atTop 0]
      with n hn hm hq hl
    change 0<lam n at hl
    change Real.log (q n*Real.log (N n)/m n/lam n)/lam n+Real.log (lam n)/lam n=_
    have hL := Real.log_pos hn
    rw [←add_div,←Real.log_mul (by positivity) hl.ne',div_mul_cancel₀ _ hl.ne']
  have hsecond : Tendsto (fun n=>m n*Real.log (q n*(∏ i,t i n)/N n)/(m n*lam n)) atTop (𝓝 (-1)) := by
    have ht := hz'.sub (tendsto_const_nhds (x:=(1:ℝ)))
    simp only [zero_sub] at ht
    apply ht.congr'
    filter_upwards [H.1.eventually_gt_atTop 1,H.2.1.1,hqscale.1,H.2.2.2.1.eventually_gt_atTop 0,
      Filter.eventually_all.mpr H.2.2.1] with n hn hm hq hl hti
    have hN : 0<N n := by linarith
    have hL := Real.log_pos hn
    have hp : 0<∏ i,t i n := Finset.prod_pos fun i _=>hti i
    have he : Real.log (q n*(∏ i,t i n)/N n)=Real.log (q n*Real.log (N n)/m n)-lam n := by
      unfold lam budgetLambda
      rw [Real.log_div (by positivity) hN.ne',Real.log_mul hq.ne' hp.ne',
        Real.log_div (by positivity) hm.ne',Real.log_mul hq.ne' hL.ne',
        Real.log_div (by positivity) (by positivity),Real.log_mul hN.ne' hL.ne',
        Real.log_mul hm.ne' hp.ne']
      ring
    rw [he]
    change 0<lam n at hl
    field_simp [hm.ne',hl.ne']
  have h := hfirst'.add hsecond
  have hv : 1-ε+(-1)= -ε := by ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [] with n
  rw [add_div]


theorem prescribed_q_scale {N m : ℕ→ℝ} {t : Fin (d+1)→ℕ→ℝ}
    (H : BudgetRange N m t) {ε : ℝ} (hε : ε<1) :
    LogScale N (fun n=>(prescribedRowBudget (N n) (m n) (fun i=>t i n) ε:ℝ)) (1/(d+2:ℕ)) := by
  let c : ℝ := (1-ε)*((d+2:ℕ):ℝ)/(d+1:ℕ)
  have hc : 0<c := by unfold c; positivity
  have hu := (H.2.1.mul (budget_lambda_scale H)).div (LogScale.log H.1)
  have h : LogScale N (fun n=>prescribedRowRaw (N n) (m n) (fun i=>t i n) ε) (1/(d+2:ℕ)) := by
    have hh := (LogScale.const H.1 hc).mul hu
    simp only [add_zero,sub_zero,zero_add] at hh
    convert hh using 1
    funext n
    unfold prescribedRowRaw c
    ring
  exact h.floor H.1 (by positivity)

/-- Actual source random m-set lower bound with individual capacities.
The probability of a cover with the stated row budget tends to zero. -/
theorem prescribed_budget_probability_tendsto_zero (N m : ℕ→ℕ) (t : Fin (d+1)→ℕ→ℕ)
    (H : BudgetRange (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun i n=>(t i n:ℝ)))
    {ε : ℝ} (he : 0<ε) (he' : ε<1)
    (T : ∀ n,(Fin (d+2)→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) :
    Tendsto (fun n=>uniformProbability (Fin (N n)) (m n)
      (fun S=>∃ B : Box (fun _ : Fin (d+2)=>Fin (N n)),
        (B 0).card≤prescribedRowBudget (N n) (m n) (fun i=>t i n) ε ∧
        (∀ i,(B i.succ).card≤t i n) ∧ Covers (T n) B S)) atTop (𝓝 0) := by
  let NN := fun n=>(N n:ℝ)
  let mm := fun n=>(m n:ℝ)
  let tt := fun i n=>(t i n:ℝ)
  let q := fun n=>prescribedRowBudget (NN n) (mm n) (fun i=>tt i n) ε
  let K := fun n=>q n+∑ i,t i n
  let lam := fun n=>budgetLambda (NN n) (mm n) (fun i=>tt i n)
  let LF := fun n=>(K n:ℝ)*Real.log (Real.exp 1*((d+2:ℕ):ℝ)*N n/K n)+
    (m n:ℝ)*Real.log ((q n:ℝ)*(∏ i,tt i n)/N n)
  have hL := prescribed_log_count_limit H he'
  have hL' : Tendsto (fun n=>LF n/(mm n*lam n)) atTop (𝓝 (-ε)) := by
    simpa [LF,K,q,NN,mm,tt,lam,Nat.cast_add,Nat.cast_sum] using hL
  have hq := prescribed_q_scale H he'
  have hmTop := H.2.1.to_atTop H.1 (by positivity)
  have hlamTop := H.2.2.2.1
  have hml : Tendsto (fun n=>mm n*lam n) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hmTop
    filter_upwards [hmTop.eventually_ge_atTop 0,hlamTop.eventually_ge_atTop 1] with n hn ht
    exact le_mul_of_one_le_right hn ht
  have hneg := hL'.neg_mul_atTop (neg_neg_of_pos he) hml
  have hLF : Tendsto LF atTop atBot := by
    apply hneg.congr'
    filter_upwards [H.2.1.1,hlamTop.eventually_gt_atTop 0] with n hmn hl
    change 0<mm n at hmn
    change 0<lam n at hl
    exact div_mul_cancel₀ _ (mul_ne_zero hmn.ne' hl.ne')
  have hbound := Real.tendsto_exp_atBot.comp hLF
  have hqsmall := (hq.div (LogScale.self H.1)).to_zero H.1 (by push_cast; field_simp; linarith [show 0≤(d:ℝ) by positivity])
  have htSm (i : Fin (d+1)) := ((budget_t_scales H i).div (LogScale.self H.1)).to_zero H.1
      (by push_cast; field_simp; linarith [show 0≤(d:ℝ) by positivity])
  have htAll : ∀ᶠ n in atTop,∀ i,tt i n/NN n≤1 := by
    rw [Filter.eventually_all]
    intro i
    exact ((htSm i).eventually_lt_const (by norm_num : (0:ℝ)<1)).mono (fun _ h=>h.le)
  have hKsmall : ∀ᶠ n in atTop,K n≤(d+2)*N n := by
    filter_upwards [hqsmall.eventually_lt_const (by norm_num : (0:ℝ)<1),htAll,H.1.eventually_gt_atTop 0] with n hq ht hn
    have hq' : q n≤N n := by
      have hh : (q n:ℝ)≤(N n:ℝ) := ((div_lt_iff₀ hn).mp hq).le.trans_eq (one_mul _)
      exact_mod_cast hh
    have ht' (i : Fin (d+1)) : t i n≤N n := by
      have hh : (t i n:ℝ)≤(N n:ℝ) := ((div_le_iff₀ hn).mp (ht i)).trans_eq (one_mul _)
      exact_mod_cast hh
    have hsum : (∑ i,t i n)≤(d+1)*N n := by
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin (d+1)=>N n) (fun i _=>ht' i))
    unfold K
    rw [show (d+2)*N n=N n+(d+1)*N n by ring]
    exact Nat.add_le_add hq' hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hKsmall,hm,H.1.eventually_gt_atTop 0,hq.1,
      Filter.eventually_all.mpr H.2.2.1] with n hk hmn hn hqn htn
    have hNp : 0<N n := by exact_mod_cast hn
    have hqp : 0<(q n:ℝ) := hqn
    have hKp : 0<(K n:ℝ) := by unfold K; push_cast; positivity
    have htprod : 0<∏ i,tt i n := Finset.prod_pos (fun i _=>htn i)
    have heq : Real.exp (LF n)=
      (Real.exp 1*((d+2:ℕ):ℝ)*N n/K n)^(K n)*((q n:ℝ)*(∏ i,tt i n)/N n)^(m n) := by
      unfold LF
      rw [Real.exp_add,←Real.log_pow,←Real.log_pow,Real.exp_log (by positivity),Real.exp_log (by positivity)]
    rw [show (Real.exp ∘ LF) n=Real.exp (LF n) from rfl,heq]
    simpa [K,q,tt,NN,mm] using prescribed_budget_probability_bound (T n) (q n) (m n) (fun i=>t i n) hNp hmn hk


/-- Worst-case target sets of the prescribed size actually exist,
for every sufficiently large member of the source parameter sequence. -/
theorem prescribed_budget_exists_hard (N m : ℕ→ℕ) (t : Fin (d+1)→ℕ→ℕ)
    (H : BudgetRange (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun i n=>(t i n:ℝ)))
    {ε : ℝ} (he : 0<ε) (he' : ε<1)
    (T : ∀ n,(Fin (d+2)→Fin (N n))→Fin (N n)) (hm : ∀ᶠ n in atTop,m n≤N n) :
    ∀ᶠ n in atTop,∃ S : Finset (Fin (N n)),S.card=m n ∧
      ¬∃ B : Box (fun _ : Fin (d+2)=>Fin (N n)),
        (B 0).card≤prescribedRowBudget (N n) (m n) (fun i=>t i n) ε ∧
        (∀ i,(B i.succ).card≤t i n) ∧ Covers (T n) B S := by
  have h := prescribed_budget_probability_tendsto_zero N m t H he he' T hm
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1),hm] with n hn hmn
  exact exists_target_not_event (by simpa using hmn) _ hn

end SharpSparseBases.WeightedAsymptotic
