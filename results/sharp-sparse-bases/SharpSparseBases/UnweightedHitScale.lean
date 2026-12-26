module
public import SharpSparseBases.UnweightedParameters

@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic.Parameters
open WeightedAsymptotic
variable {d : ℕ} (P : Parameters d)

noncomputable def rho (n : ℕ) : ℝ := (P.b n:ℝ)^(d+1)/P.N n
noncomputable def tau (ε : ℝ) (n : ℕ) : ℝ := (P.N n:ℝ)/(P.B ε n:ℝ)^(d+1)
noncomputable def theta (ε : ℝ) (n : ℕ) : ℝ := ((P.k ε n-1:ℕ):ℝ)/((P.r n-1:ℕ):ℝ)
noncomputable def threshold (ε : ℝ) (n : ℕ) : ℝ := 1/(P.L n*P.tau ε n*(P.theta ε n)^2)
noncomputable def exceptional (ε : ℝ) (n : ℕ) : ℕ := ⌈(P.N n:ℝ)^(ε/(2*(d+2:ℕ)))⌉₊
noncomputable def pivotRows (ε : ℝ) (n : ℕ) : ℕ := ⌊sqrt (P.exceptional ε n:ℝ)⌋₊
noncomputable def mu (ε : ℝ) (n : ℕ) : ℝ := (P.R n:ℝ)*(((P.r n-1).choose (P.k ε n-1):ℝ)*
  ( (P.b n).descFactorial (P.k ε n):ℝ)^(d+1)/(P.N n:ℝ)^(P.k ε n))

theorem tau_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (P.tau ε) (1/(d+2:ℕ)) := by
  have h := (LogScale.self H.N_top).div ((P.B_scale H he0 he).pow (d+1))
  have heq : (1:ℝ)-(d+1:ℕ)*(1/(d+2:ℕ))=1/(d+2:ℕ) := by field_simp; push_cast; ring
  rw [←heq]; exact h

theorem theta_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (P.theta ε) (-(1/(d+2:ℕ))) := by
  have hsub {f:ℕ→ℕ} {a:ℝ} (hf:LogScale P.nR (fun n=>(f n:ℝ)) a)
      (ht:Tendsto (fun n=>(f n:ℝ)) atTop atTop) : LogScale P.nR (fun n=>((f n-1:ℕ):ℝ)) a := by
    have h1 : Tendsto (fun n=>((f n-1:ℕ):ℝ)/(f n:ℝ)) atTop (𝓝 1) := by
      apply (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_nhds.div_atTop ht : Tendsto (fun n=>(1:ℝ)/f n) atTop (𝓝 0)) : Tendsto (fun n=>1-1/(f n:ℝ)) atTop (𝓝 1)).congr'
      filter_upwards [ht.eventually_ge_atTop 2] with n hn
      have hN : 1≤f n := by exact_mod_cast (show (1:ℝ)≤f n by linarith)
      rw [Nat.cast_sub hN,Nat.cast_one]
      field_simp [show (f n:ℝ)≠0 by linarith]
    apply LogScale.of_ratio_one H.N_top hf _ h1
    filter_upwards [ht.eventually_gt_atTop 1] with n hn
    have hN : 1<f n := by exact_mod_cast hn
    exact_mod_cast (show 0<f n-1 by omega)
  have hk := hsub (P.k_scale H he0 he) (P.k_top H he)
  have hr := hsub (P.r_scale H) ((P.r_scale H).to_atTop H.N_top (by positivity))
  change LogScale P.nR (fun n=>((P.k ε n-1:ℕ):ℝ)/((P.r n-1:ℕ):ℝ)) _
  simpa using hk.div hr

theorem threshold_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (P.threshold ε) (1/(d+2:ℕ)) := by
  have h := (LogScale.const H.N_top (show 0<(1:ℝ) by norm_num)).div
    (((LogScale.log H.N_top).mul (P.tau_scale H he0 he)).mul ((P.theta_scale H he0 he).pow 2))
  have heq : (0:ℝ)-(0+1/(d+2:ℕ)+2*(-(1/(d+2:ℕ))))=1/(d+2:ℕ) := by ring
  rw [←heq]; exact h

theorem exceptional_scale (H:P.InRange) {ε:ℝ} (he:0<ε) :
    LogScale P.nR (fun n=>(P.exceptional ε n:ℝ)) (ε/(2*(d+2:ℕ))) := by
  let f (n:ℕ) := (P.N n:ℝ)^(ε/(2*(d+2:ℕ)))
  have hf : LogScale P.nR f (ε/(2*(d+2:ℕ))) := by
    simpa [f,nR] using (LogScale.self H.N_top).rpow (ε/(2*(d+2:ℕ)))
  have ht := hf.to_atTop H.N_top (by positivity)
  have h2 := (LogScale.const H.N_top (by norm_num:0<(2:ℝ))).mul hf
  apply LogScale.squeeze H.N_top hf (by simpa using h2)
  · filter_upwards [hf.1] with n hn
    exact Nat.le_ceil _
  · filter_upwards [ht.eventually_ge_atTop 1] with n hn
    have hh := Nat.ceil_lt_add_one (show 0≤f n by linarith)
    exact hh.le.trans (by linarith)

theorem pivotRows_scale (H:P.InRange) {ε:ℝ} (he:0<ε) :
    LogScale P.nR (fun n=>(P.pivotRows ε n:ℝ)) (ε/(4*(d+2:ℕ))) := by
  have h := (P.exceptional_scale H he).rpow (1/2:ℝ)
  have hh := h.floor H.N_top (by positivity)
  have heq : (1/2:ℝ)*(ε/(2*(d+2:ℕ)))=ε/(4*(d+2:ℕ)) := by ring
  rw [heq] at hh
  simpa [pivotRows,Real.sqrt_eq_rpow] using hh

theorem rawHit_identity (H:P.InRange) :
    ∀ᶠ n in atTop,(P.r n:ℝ)*(P.rawB n)^(d+1)/P.N n =
      P.L n*exp (-((d+2:ℕ):ℝ)*P.w n) := by
  filter_upwards [H.N_top.eventually_gt_atTop 1,(P.r_scale H).1] with n hN hr
  have hN0 : 0<(P.N n:ℝ) := by linarith
  have hL : 0<P.L n := log_pos hN
  have hroot : 0<rootScale (d+2) (P.N n) := by unfold rootScale; positivity
  have hw : exp (-P.w n)=(P.r n:ℝ)/(rootScale (d+2) (P.N n)*P.L n) := by
    unfold w primeSparseU
    change exp (-log (rootScale (d+2) (P.N n)*P.L n/(P.r n:ℝ))) = _
    rw [exp_neg,exp_log (div_pos (mul_pos hroot hL) hr),inv_div]
  rw [show -((d+2:ℕ):ℝ)*P.w n=(d+2:ℕ)*(-P.w n) by ring,Real.exp_natCast_mul,hw]
  have hpow : rootScale (d+2) (P.N n)^(d+2)=P.N n := by
    unfold rootScale
    rw [←Real.rpow_mul_natCast hN0.le,inv_mul_cancel₀ (by positivity : ((d+2:ℕ):ℝ)≠0),Real.rpow_one]
  unfold rawB
  rw [div_pow,div_pow,mul_pow,hpow]
  rw [show d+2=d+1+1 by omega,pow_succ,pow_succ]
  field_simp [hN0.ne',hL.ne']
  ring

theorem r_rho_le (H:P.InRange) :
    ∀ᶠ n in atTop,(P.r n:ℝ)*P.rho n≤P.L n*exp (-((d+2:ℕ):ℝ)*P.w n) := by
  filter_upwards [P.rawHit_identity H,(P.rawB_scale H).1,H.N_top.eventually_gt_atTop 1] with n he hb hN
  rw [←he]; unfold rho
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (P.b n)) (Nat.floor_le hb.le) (d+1)
  have hdiv := div_le_div_of_nonneg_right h (by positivity : 0≤(P.N n:ℝ))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)

theorem B_raw_ratio (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>(P.B ε n:ℝ)/P.rawB n) atTop (𝓝 1) := by
  apply (by simpa using (P.B_ratio H he0 he).mul (P.b_ratio H) : Tendsto
    (fun n=>(P.B ε n:ℝ)/P.b n*((P.b n:ℝ)/P.rawB n)) atTop (𝓝 1)).congr'
  filter_upwards [(P.b_scale H).1] with n hb
  field_simp [hb.ne']

theorem B_hit_ge_exp (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    ∀ᶠ n in atTop,exp (-((d+2:ℕ):ℝ)*P.w n) ≤
      (P.r n:ℝ)*(P.B ε n:ℝ)^(d+1)/((P.k ε n:ℝ)*P.N n) := by
  have hr : Tendsto (fun n=>((P.B ε n:ℝ)/P.rawB n)^(d+1)) atTop (𝓝 1) := by simpa using (P.B_raw_ratio H he0 he).pow (d+1)
  filter_upwards [P.rawHit_identity H,hr.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)),
    (P.k_div_L_zero H he).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    (P.k_scale H he0 he).1,H.N_top.eventually_gt_atTop 1,(P.rawB_scale H).1] with n he hB hk hkpos hN hb
  have hL : 0<P.L n := log_pos hN
  have hN0 : 0<(P.N n:ℝ) := by linarith
  have hkl : (P.k ε n:ℝ)/P.L n≤((P.B ε n:ℝ)/P.rawB n)^(d+1) := hk.le.trans hB.le
  have hmul : (P.k ε n:ℝ)≤P.L n*((P.B ε n:ℝ)/P.rawB n)^(d+1) := (div_le_iff₀ hL).mp hkl |>.trans_eq (mul_comm _ _)
  apply (le_div_iff₀ (mul_pos hkpos hN0)).mpr
  calc
    _ ≤ (P.L n*((P.B ε n:ℝ)/P.rawB n)^(d+1))*(P.N n:ℝ)*exp (-((d+2:ℕ):ℝ)*P.w n) := by
      nlinarith [mul_le_mul_of_nonneg_right hmul (show 0≤(P.N n:ℝ)*exp (-((d+2:ℕ):ℝ)*P.w n) by positivity)]
    _ = _ := by
      have hhe : P.L n*exp (-((d+2:ℕ):ℝ)*P.w n) = (P.r n:ℝ)*(P.rawB n)^(d+1)/P.N n := he.symm
      rw [show P.L n*((P.B ε n:ℝ)/P.rawB n)^(d+1)*(P.N n:ℝ)*exp (-((d+2:ℕ):ℝ)*P.w n) =
        (P.L n*exp (-((d+2:ℕ):ℝ)*P.w n))*(P.N n:ℝ)*((P.B ε n:ℝ)/P.rawB n)^(d+1) by ring,
        hhe,div_pow]
      field_simp [hb.ne',hN0.ne']

end SharpSparseBases.UnweightedAsymptotic.Parameters
