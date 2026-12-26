module
public import SharpSparseBases.UnweightedMomentError
public import SharpSparseBases.UnweightedLocalUpper
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic.Parameters
open WeightedAsymptotic
variable {d : ℕ} (P:Parameters d)

noncomputable def C (ε:ℝ) (n:ℕ) := unweightedMomentC (P.R n) (P.r n) (P.N n) d (P.b n) (P.k ε n)
  (P.exceptional ε n) (P.Q n) (P.threshold ε n)

theorem threshold_exponent_zero (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>P.tau ε n*(P.theta ε n)^2*P.threshold ε n) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Real.tendsto_log_atTop.comp H.N_top)
  apply ht.congr'
  filter_upwards [H.N_top.eventually_gt_atTop 1,(P.tau_scale H he0 he).1,(P.theta_scale H he0 he).1] with n hn htau htheta
  unfold threshold
  change 1/P.L n = _
  field_simp [show P.L n≠0 from (log_pos hn).ne',htau.ne',htheta.ne']

theorem bad_ratio_zero (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    Tendsto (fun n=>((P.exceptional ε n:ℝ)+1)*
      min (exp ((P.k ε n:ℝ)*P.r n*P.rho n)) (P.Mupper ε n)/P.mu ε n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (P.bad_ratio_upper_zero H he0 he)
  · filter_upwards [] with n
    unfold Mupper mu; positivity
  · filter_upwards [] with n
    have hm : 0≤P.mu ε n := by unfold mu; positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hm

theorem C_one (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    Tendsto (P.C ε) atTop (𝓝 1) := by
  have h1 := P.Dloss_one H he0.le he
  have h2 : Tendsto (fun n=>exp (P.tau ε n*(P.theta ε n)^2*P.threshold ε n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (P.threshold_exponent_zero H he0.le he)
  have h3 := (tendsto_const_nhds (x:=(1:ℝ))).add (P.ordinary_error_zero H he0.le he)
  have h4 := P.bad_ratio_zero H he0 he
  have hh := h1.mul ((h2.mul h3).add h4)
  apply (by simpa only [mul_one,one_mul,add_zero] using hh : Tendsto (fun n => P.Dloss ε n *
    (exp (P.tau ε n*(P.theta ε n)^2*P.threshold ε n)*(1+(P.r n:ℝ)/P.R n*(2*P.tau ε n*P.theta ε n+(P.tau ε n)^2*(P.theta ε n)^2))+
      ((P.exceptional ε n:ℝ)+1)*min (exp ((P.k ε n:ℝ)*P.r n*P.rho n)) (P.Mupper ε n)/P.mu ε n)) atTop (𝓝 1)).congr'
  filter_upwards [] with n
  rfl

theorem C_legal (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    ∀ᶠ n in atTop, 0<P.C ε n ∧ P.C ε n≤2 := by
  filter_upwards [(P.C_one H he0 he).eventually (Ioo_mem_nhds (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2))] with n hn
  exact ⟨hn.1,hn.2.le⟩

end SharpSparseBases.UnweightedAsymptotic.Parameters
