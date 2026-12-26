module
public import SharpSparseBases.WeightedHitScale

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
namespace Parameters
variable {d:ℕ} (P:Parameters d)

noncomputable def tau (ε:ℝ) (n:ℕ) : ℝ := P.N n/((P.B ε n:ℝ)*(P.T0 n:ℝ))
noncomputable def sigma (n:ℕ) : ℝ := (P.T0 n:ℝ)/P.ell n
noncomputable def mu (R0:ℕ→ℝ) (ε:ℝ) (n:ℕ) : ℝ :=
  R0 n*(P.k ε n:ℝ)*((P.b (Fin.last d) n).choose (P.k ε n):ℝ)*(P.ell n/P.N n)*
    ((P.T0 n:ℝ)/P.N n)^(P.k ε n-1)
noncomputable def badDebit (ε:ℝ) (n:ℕ) : ℝ :=
  ((P.exceptional ε n:ℝ)+1)*(P.k ε n:ℝ)*
    Real.exp (2*Real.sqrt ((P.k ε n:ℝ)*P.hits n))
noncomputable def ordinaryError (ε:ℝ) (n:ℕ) : ℝ :=
  P.N n/(P.B ε n:ℝ)+(P.k ε n:ℝ)*P.tau ε n*P.r n*P.ell n+
    ((P.k ε n:ℝ)+(P.k ε n:ℝ)^2*P.tau ε n)*P.tau ε n*(P.T0 n:ℝ)

theorem sigma_scale (H:P.InRange) : LogScale P.N P.sigma (1/(d+2:ℕ)) := by
  have hh := (P.T0_scale H).div (P.ell_scale H)
  have he : (((d+1:ℕ):ℝ)/(d+2:ℕ))-(d:ℝ)/(d+2:ℕ)=1/(d+2:ℕ) := by push_cast; ring
  rw [←he]
  exact hh

theorem tau_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) : LogScale P.N (P.tau ε) 0 := by
  have hh := (LogScale.self H.N_top).div ((P.B_scale H he0 he).mul (P.T0_scale H))
  have heq : (1:ℝ)-(1/(d+2:ℕ)+((d+1:ℕ):ℝ)/(d+2:ℕ))=0 := by
    have hn:((d+2:ℕ):ℝ)≠0:=by positivity
    field_simp [hn]; push_cast; ring
  rw [←heq]
  exact hh

theorem exceptional_add_one_scale (H:P.InRange) {ε:ℝ} (he:0<ε) :
    LogScale P.N (fun n=>(P.exceptional ε n:ℝ)+1) (ε/(2*(d+2:ℕ))) := by
  have h := P.exceptional_scale H he
  apply LogScale.squeeze H.N_top h (show LogScale P.N (fun n=>2*(P.exceptional ε n:ℝ)) _ by
    simpa using (LogScale.const H.N_top (by norm_num:0<(2:ℝ))).mul h)
  · filter_upwards [] with n
    linarith
  · filter_upwards [(h.to_atTop H.N_top (by positivity)).eventually_ge_atTop 1] with n hn
    linarith

theorem sqrt_exp_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.N (fun n=>Real.exp (2*Real.sqrt ((P.k ε n:ℝ)*P.hits n))) 0 := by
  refine ⟨Filter.Eventually.of_forall (fun _=>Real.exp_pos _),?_⟩
  simp_rw [Real.log_exp]
  have hzero : Tendsto (fun n=>2*Real.sqrt (2*Real.exp (-P.w n))) atTop (𝓝 0) := by
    have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (P.w_top H))).const_mul 2
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using hsq.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hzero
  · filter_upwards [H.N_top.eventually_gt_atTop 1] with n hn
    exact div_nonneg (by positivity) (Real.log_pos hn).le
  · filter_upwards [H.N_top.eventually_gt_atTop 1,
      (P.hits_ratio H).eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      (P.k_scale H he0 he).1,
      (P.k_div_L_zero H he).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn hhit hk hkl
    have hL : 0<P.L n:=Real.log_pos hn
    have hh : P.hits n≤2*(P.L n*Real.exp (-P.w n)) :=
      ((div_lt_iff₀ (mul_pos hL (Real.exp_pos _))).mp hhit).le
    have hk' : (P.k ε n:ℝ)≤P.L n := by simpa using ((div_lt_iff₀ hL).mp hkl).le
    have hhitnon : 0≤P.hits n := by unfold hits; positivity
    have hsq : (P.k ε n:ℝ)*P.hits n≤(P.L n)^2*(2*Real.exp (-P.w n)) := by
      calc
        _ ≤ P.L n*(2*(P.L n*Real.exp (-P.w n))) := mul_le_mul hk' hh hhitnon hL.le
        _ = _ := by ring
    have hsq' := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL.le] at hsq'
    change 2*Real.sqrt ((P.k ε n:ℝ)*P.hits n)/P.L n≤_
    apply (div_le_iff₀ hL).mpr
    nlinarith

theorem badDebit_scale (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    LogScale P.N (P.badDebit ε) (ε/(2*(d+2:ℕ))) := by
  have h := ((P.exceptional_add_one_scale H he0).mul (P.k_scale H he0.le he)).mul (P.sqrt_exp_scale H he0.le he)
  change LogScale P.N (fun n=>((P.exceptional ε n:ℝ)+1)*(P.k ε n:ℝ)*Real.exp (2*Real.sqrt ((P.k ε n:ℝ)*P.hits n))) _
  simpa using h

theorem choose_lower_B {b k:ℕ} (_hk:0<k) (hkb:k≤b) :
    (((b-k+1:ℕ):ℝ)/(k:ℝ))^k≤(b.choose k:ℝ) := by
  have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hB : b-k+1=b+1-k := by omega
  rw [hB,div_pow]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hf).trans (Nat.pow_le_choose k b)


noncomputable def muLower (R0:ℕ→ℝ) (ε:ℝ) (n:ℕ) :=
  R0 n*(P.k ε n:ℝ)/P.sigma n*P.N n^(-(1-ε)*(d+1:ℕ)/(d+2:ℕ))

theorem muLower_scale (H:P.InRange) {R0:ℕ→ℝ} (hR:LogScale P.N R0 1)
    {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.N (P.muLower R0 ε) (ε*(d+1:ℕ)/(d+2:ℕ)) := by
  have h := ((hR.mul (P.k_scale H he0 he)).div (P.sigma_scale H)).mul
    ((LogScale.self H.N_top).rpow (-(1-ε)*(d+1:ℕ)/(d+2:ℕ)))
  change LogScale P.N (fun n=>R0 n*(P.k ε n:ℝ)/P.sigma n*P.N n^(-(1-ε)*(d+1:ℕ)/(d+2:ℕ))) _
  convert h using 1
  have hn:((d+2:ℕ):ℝ)≠0:=by positivity
  field_simp [hn]
  push_cast
  ring

theorem mu_lower_eventually (H:P.InRange) {R0:ℕ→ℝ} (hR:LogScale P.N R0 1)
    {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    ∀ᶠ n in atTop,P.muLower R0 ε n≤P.mu R0 ε n := by
  have hratio := P.k_div_b_zero H he0 he
  have hb := (P.b_scale H (Fin.last d)).to_atTop H.N_top (by positivity)
  filter_upwards [P.B_hit_ge_exp H he0 he, hR.1,H.N_top.eventually_gt_atTop 1,
    (P.k_top H he).eventually_gt_atTop 0,(P.T0_scale H).1,(P.ell_scale H).1,
    (P.rawK_top H he).eventually_gt_atTop 0,(P.w_top H).eventually_gt_atTop 0,
    hratio.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),hb.eventually_gt_atTop 0]
    with n hhit hR hn hk hT hell hraw hw hratio hb
  have hkb:P.k ε n≤P.b (Fin.last d) n := by
    exact_mod_cast (show (P.k ε n:ℝ)≤P.b (Fin.last d) n by simpa using ((div_lt_iff₀ hb).mp hratio).le)
  have hkNat:0<P.k ε n := by exact_mod_cast hk
  have hN : 0<P.N n:=zero_lt_one.trans hn
  have hchoose := choose_lower_B hkNat hkb
  let p := (P.T0 n:ℝ)/P.N n
  have hp : 0<p := div_pos hT hN
  have hpow : Real.exp (-P.w n)^(P.k ε n)≤
      ((P.B ε n:ℝ)*p/(P.k ε n:ℝ))^(P.k ε n) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hhit _
  have hprod : ((P.B ε n:ℝ)*p/(P.k ε n:ℝ))^(P.k ε n)≤
      ((P.b (Fin.last d) n).choose (P.k ε n):ℝ)*p^(P.k ε n) := by
    have heq : ((P.B ε n:ℝ)*p/(P.k ε n:ℝ)) = (P.B ε n:ℝ)/(P.k ε n:ℝ)*p := by ring
    rw [heq,mul_pow]
    exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp.le _)
  have hkprice : (P.k ε n:ℝ)*P.w n≤(1-ε)*(d+1:ℕ)*P.L n/(d+2:ℕ) := by
    have hh := mul_le_mul_of_nonneg_right (Nat.floor_le hraw.le) hw.le
    change (P.k ε n:ℝ)*P.w n≤_ at hh
    refine hh.trans_eq ?_
    unfold rawK
    field_simp [hw.ne']
  have hexp : P.N n^(-(1-ε)*(d+1:ℕ)/(d+2:ℕ)) ≤ Real.exp (-P.w n)^(P.k ε n) := by
    rw [Real.rpow_def_of_pos hN,←Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    change P.L n*(-(1-ε)*(d+1:ℕ)/(d+2:ℕ)) ≤ (P.k ε n:ℝ)*(-P.w n)
    rw [show P.L n*(-(1-ε)*(d+1:ℕ)/(d+2:ℕ)) = -((1-ε)*(d+1:ℕ)*P.L n/(d+2:ℕ)) by ring,show (P.k ε n:ℝ)*(-P.w n) = -((P.k ε n:ℝ)*P.w n) by ring]
    exact neg_le_neg hkprice
  have hfinal := hexp.trans (hpow.trans hprod)
  have hsigma : 0<P.sigma n := div_pos hT hell
  have hfac : 0≤R0 n*(P.k ε n:ℝ)/P.sigma n := by positivity
  refine (mul_le_mul_of_nonneg_left hfinal hfac).trans_eq ?_
  unfold mu sigma p
  have hk' : P.k ε n = P.k ε n-1+1 := by omega
  conv_lhs => rw [hk',pow_succ]
  rw [Nat.sub_add_cancel hkNat]
  field_simp [hN.ne',hT.ne',hell.ne']

theorem bad_ratio_zero (H:P.InRange) {R0:ℕ→ℝ} (hR:LogScale P.N R0 1)
    {ε:ℝ} (he0:0<ε) (he:ε<1) :
    Tendsto (fun n=>P.badDebit ε n/P.mu R0 ε n) atTop (𝓝 0) := by
  have hl := P.muLower_scale H hR he0.le he
  have hsmall := (P.badDebit_scale H he0 he).div hl
  have hneg : ε/(2*(d+2:ℕ))-ε*(d+1:ℕ)/(d+2:ℕ)<0 := by
    have hn : 0<((d+2:ℕ):ℝ) := by positivity
    have h : ε/2<ε*(d+1:ℕ) := by
      have hd:0≤(d:ℝ):=by positivity
      push_cast
      nlinarith
    rw [show ε/(2*(d+2:ℕ))=ε/2/(d+2:ℕ) by ring]
    exact sub_neg.mpr ((div_lt_div_iff_of_pos_right hn).mpr h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) (hsmall.to_zero H.N_top hneg)
  · filter_upwards [hl.1,P.mu_lower_eventually H hR he0.le he,(P.badDebit_scale H he0 he).1] with n hl hm hb
    exact div_nonneg hb.le (hl.trans_le hm).le
  · filter_upwards [hl.1,P.mu_lower_eventually H hR he0.le he,(P.badDebit_scale H he0 he).1] with n hl hm hb
    exact div_le_div_of_nonneg_left hb.le hl hm

theorem exp_overlap_one (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    Tendsto (fun n=>Real.exp ((P.k ε n:ℝ)^2*P.tau ε n*P.delta ε n)) atTop (𝓝 1) := by
  have h := (((P.k_scale H he0.le he).pow 2).mul (P.tau_scale H he0.le he)).mul (P.delta_scale H ε)
  have hneg: (2:ℕ)*(0:ℝ)+0+(-gamma (d:=d) ε)<0 := by simp; unfold gamma; positivity
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (h.to_zero H.N_top hneg)

theorem ordinary_error_ratio_zero (H:P.InRange) {R0:ℕ→ℝ} (hR:LogScale P.N R0 1)
    {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>P.ordinaryError ε n/R0 n) atTop (𝓝 0) := by
  have b := P.B_scale H he0 he
  have k := P.k_scale H he0 he
  have t := P.tau_scale H he0 he
  have r := P.r_scale H
  have l := P.ell_scale H
  have T := P.T0_scale H
  have h1 := ((LogScale.self H.N_top).div b).div hR
  have h2 := (((k.mul t).mul r).mul l).div hR
  have h3 := ((k.mul t).mul T).div hR
  have h4 := ((((k.pow 2).mul t).mul t).mul T).div hR
  have hN : 0<((d+2:ℕ):ℝ) := by positivity
  have neg1 : (1:ℝ)-1/(d+2:ℕ)-1<0 := by linarith [show 0<(1:ℝ)/(d+2:ℕ) by positivity]
  have neg2 : (0:ℝ)+0+1/(d+2:ℕ)+(d:ℝ)/(d+2:ℕ)-1<0 := by
    have heq : (1:ℝ)/(d+2:ℕ)+(d:ℝ)/(d+2:ℕ)=1-1/(d+2:ℕ) := by field_simp; push_cast; ring
    linarith [show 0<(1:ℝ)/(d+2:ℕ) by positivity]
  have neg3 : (0:ℝ)+0+((d+1:ℕ):ℝ)/(d+2:ℕ)-1<0 := by
    push_cast
    rw [zero_add,zero_add] at *
    have hh : ((d:ℝ)+1)/(d+2)<1 := (div_lt_iff₀ (by positivity : 0<(d:ℝ)+2)).mpr (by linarith)
    linarith
  have neg4 : (2:ℕ)*(0:ℝ)+0+0+((d+1:ℕ):ℝ)/(d+2:ℕ)-1<0 := by simpa using neg3
  have ht:=(((h1.to_zero H.N_top neg1).add (h2.to_zero H.N_top neg2)).add (h3.to_zero H.N_top neg3)).add (h4.to_zero H.N_top neg4)
  apply (show Tendsto _ atTop (𝓝 (0:ℝ)) by simpa using ht).congr
  intro n
  unfold ordinaryError
  ring

end Parameters
end SharpSparseBases.WeightedAsymptotic
