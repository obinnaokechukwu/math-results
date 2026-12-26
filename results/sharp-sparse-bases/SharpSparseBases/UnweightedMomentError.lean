module
public import SharpSparseBases.UnweightedMomentScale
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic.Parameters
open WeightedAsymptotic
variable {d : ℕ} (P:Parameters d)

noncomputable def Mupper (ε:ℝ) (n:ℕ) := exp (2*sqrt ((P.k ε n:ℝ)*(P.r n:ℝ)*P.rho n))
noncomputable def Dloss (ε:ℝ) (n:ℕ) := overlapLoss d (P.b n) (P.k ε n) (P.N n) (P.Q n)

theorem Mupper_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (P.Mupper ε) 0 := by
  refine ⟨Filter.Eventually.of_forall fun _=>exp_pos _,?_⟩
  have hzero : Tendsto (fun n=>2*sqrt (exp (-((d+2:ℕ):ℝ)*P.w n))) atTop (𝓝 0) := by
    have ht := tendsto_exp_atBot.comp ((P.w_top H).const_mul_atTop_of_neg (show -((d+2:ℕ):ℝ)<0 by exact neg_lt_zero.mpr (by positivity)))
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp ht).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · filter_upwards [H.N_top.eventually_gt_atTop 1] with n hn
    unfold Mupper; rw [log_exp]; exact div_nonneg (by positivity) (log_pos hn).le
  · filter_upwards [H.N_top.eventually_gt_atTop 1,P.r_rho_le H,P.k_le_L_eventually H he0 he] with n hn hhit hk
    have hL : 0<P.L n := log_pos hn
    have hsq : (P.k ε n:ℝ)*(P.r n:ℝ)*P.rho n≤(P.L n)^2*exp (-((d+2:ℕ):ℝ)*P.w n) := by
      rw [mul_assoc]
      have h := mul_le_mul hk hhit (by unfold rho; positivity) hL.le
      nlinarith only [h]
    have hh := sqrt_le_sqrt hsq
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hL.le] at hh
    unfold Mupper; rw [log_exp]
    apply (div_le_iff₀ hL).mpr
    nlinarith only [hh]

theorem exceptional_add_one_scale (H:P.InRange) {ε:ℝ} (he:0<ε) :
    LogScale P.nR (fun n=>(P.exceptional ε n:ℝ)+1) (ε/(2*(d+2:ℕ))) := by
  have h := P.exceptional_scale H he
  apply LogScale.squeeze H.N_top h (show LogScale P.nR (fun n=>2*(P.exceptional ε n:ℝ)) _ by
    simpa using (LogScale.const H.N_top (by norm_num:0<(2:ℝ))).mul h)
  · filter_upwards [] with n; linarith
  · filter_upwards [(h.to_atTop H.N_top (by positivity)).eventually_ge_atTop 1] with n hn; linarith

theorem bad_ratio_upper_zero (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    Tendsto (fun n=>((P.exceptional ε n:ℝ)+1)*P.Mupper ε n/P.mu ε n) atTop (𝓝 0) := by
  have h := ((P.exceptional_add_one_scale H he0).mul (P.Mupper_scale H he0.le he)).div (P.muLower_scale H he0.le he)
  have hneg : ε/(2*(d+2:ℕ))+0-ε*(d+1:ℕ)/(d+2:ℕ)<0 := by
    have hh : 0<((d+2:ℕ):ℝ) := by positivity
    have h1 : ε/2<ε*(d+1:ℕ) := by push_cast; nlinarith
    rw [show ε/(2*(d+2:ℕ))=ε/2/(d+2:ℕ) by ring,add_zero]
    exact sub_neg.mpr ((div_lt_div_iff_of_pos_right hh).mpr h1)
  have ht := h.to_zero H.N_top hneg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [] with n
    unfold mu Mupper; positivity
  · filter_upwards [P.mu_lower_eventually H he0.le he,(P.muLower_scale H he0.le he).1] with n hμ hl
    exact div_le_div_of_nonneg_left (by unfold Mupper; positivity) hl hμ

theorem tau_theta_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (fun n=>P.tau ε n*P.theta ε n) 0 := by
  simpa using (P.tau_scale H he0 he).mul (P.theta_scale H he0 he)

theorem ordinary_error_zero (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>(P.r n:ℝ)/P.R n*(2*P.tau ε n*P.theta ε n+(P.tau ε n)^2*(P.theta ε n)^2)) atTop (𝓝 0) := by
  have hbase := (P.r_scale H).div H.R_scale
  have ht := P.tau_theta_scale H he0 he
  have h1 := hbase.mul ((LogScale.const H.N_top (by norm_num:0<(2:ℝ))).mul ht)
  have h2 := hbase.mul (ht.pow 2)
  have hneg : (1:ℝ)/(d+2:ℕ)-1<0 := by
    have hh : (1:ℝ)<(d+2:ℕ) := by push_cast; linarith
    exact sub_neg.mpr (div_lt_one (by positivity) |>.mpr hh)
  have ht1 := h1.to_zero H.N_top (by simpa using hneg)
  have ht2 := h2.to_zero H.N_top (by simpa using hneg)
  apply (by simpa using ht1.add ht2 : Tendsto (fun n=>(P.r n:ℝ)/P.R n*(2*(P.tau ε n*P.theta ε n))+
    (P.r n:ℝ)/P.R n*(P.tau ε n*P.theta ε n)^2) atTop (𝓝 0)).congr'
  filter_upwards [] with n
  ring

theorem Dloss_one (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (P.Dloss ε) atTop (𝓝 1) := by
  by_cases hd:d=0
  · have heq : P.Dloss ε = fun _=>1 := by funext n; simp [Dloss,overlapLoss,hd]
    rw [heq]; exact tendsto_const_nhds
  · let f (n:ℕ) := (P.Q n)^2*(P.N n:ℝ)^(1/(2*((d+1):ℝ)))/(P.B ε n:ℝ)
    let e (n:ℕ) := (d+1)*(P.k ε n)*(P.k ε n)
    have hf := (((H.Q_scale.pow 2).mul ((LogScale.self H.N_top).rpow (1/(2*((d+1):ℝ))))).div (P.B_scale H he0 he))
    have he := ((LogScale.const H.N_top (show 0<((d+1:ℕ):ℝ) by positivity)).mul (P.k_scale H he0 he)).mul (P.k_scale H he0 he)
    have hf' : LogScale P.nR f (1/(2*((d+1):ℝ))-1/(d+2:ℕ)) := by simpa [f] using hf
    have he' : LogScale P.nR (fun n=>(e n:ℝ)) 0 := by simpa [e,Nat.cast_mul] using he
    have hneg : 1/(2*((d+1):ℝ))-1/(d+2:ℕ)<0 := by
      have hh : 0<d := Nat.pos_of_ne_zero hd
      have h1 : ((d+2:ℕ):ℝ)<2*((d+1):ℝ) := by push_cast; linarith [show (0:ℝ)<d by exact_mod_cast hh]
      exact sub_neg.mpr (one_div_lt_one_div_of_lt (by positivity) h1)
    have hz := (he'.mul hf').to_zero H.N_top (by simpa using hneg)
    have hExp : Tendsto (fun n=>exp ((e n:ℝ)*f n)) atTop (𝓝 1) := by simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hz
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
    · filter_upwards [hf'.1] with n hn
      unfold Dloss overlapLoss
      rw [ite_eq_right hd]
      change 1≤(1+f n)^e n
      exact one_le_pow₀ (by linarith)
    · filter_upwards [hf'.1] with n hn
      unfold Dloss overlapLoss
      rw [ite_eq_right hd]
      change (1+f n)^e n≤_
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using add_one_le_exp (f n)) _

end SharpSparseBases.UnweightedAsymptotic.Parameters
