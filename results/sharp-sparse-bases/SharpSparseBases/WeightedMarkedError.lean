module
public import SharpSparseBases.WeightedMarkedScale

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
namespace Parameters
variable {d:ℕ} (P:Parameters d)

noncomputable def momentRatio (R0:ℕ→ℝ) (ε:ℝ) (n:ℕ) :=
  Real.exp ((P.k ε n:ℝ)^2*P.tau ε n*P.delta ε n)*
    (1+P.ordinaryError ε n/R0 n)+P.badDebit ε n/P.mu R0 ε n

theorem momentRatio_one (H:P.InRange) {R0:ℕ→ℝ} (hR:LogScale P.N R0 1)
    {ε:ℝ} (hε:0<ε) (hε':ε<1) :
    Tendsto (P.momentRatio R0 ε) atTop (𝓝 1) := by
  have h := ((P.exp_overlap_one H hε hε').mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (P.ordinary_error_ratio_zero H hR hε.le hε'))).add
    (P.bad_ratio_zero H hR hε hε')
  change Tendsto (fun n=>Real.exp ((P.k ε n:ℝ)^2*P.tau ε n*P.delta ε n)*
    (1+P.ordinaryError ε n/R0 n)+P.badDebit ε n/P.mu R0 ε n) atTop (𝓝 1)
  simpa using h

theorem penalty_upper_zero (H:P.InRange) {ε:ℝ} (hε:0≤ε) (hε':ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)^2*2*P.g n*P.ell n/(P.T0 n:ℝ)) atTop (𝓝 0) := by
  have h := (((((P.k_scale H hε hε').pow 2).mul (LogScale.const H.N_top (by norm_num:0<(2:ℝ)))).mul (P.g_scale H)).mul
    (P.ell_scale H)).div (P.T0_scale H)
  have hneg : (2:ℕ)*(0:ℝ)+0+0+(d:ℝ)/(d+2:ℕ)-((d+1:ℕ):ℝ)/(d+2:ℕ)<0 := by
    simp only [Nat.cast_ofNat,mul_zero,zero_add]
    apply sub_neg.mpr
    apply div_lt_div_of_pos_right _ (by positivity)
    push_cast
    linarith
  exact h.to_zero H.N_top hneg

theorem penalty_half_eventually (H:P.InRange) {ε:ℝ} (hε:0≤ε) (hε':ε<1) :
    ∀ᶠ n in atTop,(Nat.choose (P.k ε n) 2:ℝ)*2*P.g n*P.ell n/(P.T0 n:ℝ)≤1/2 := by
  filter_upwards [(P.penalty_upper_zero H hε hε').eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    (P.g_scale H).1,(P.ell_scale H).1,(P.T0_scale H).1] with n hn hg hell ht
  refine le_trans ?_ hn.le
  have hchoose: (Nat.choose (P.k ε n) 2:ℝ)≤(P.k ε n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow (P.k ε n) 2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hchoose (by norm_num)) hg.le) hell.le) ht.le

theorem retained_count_scale (H:P.InRange) {R R0:ℕ→ℝ} (hR:LogScale P.N R 1)
    (h0:∀ᶠ n in atTop,R n/(P.g n*P.loss n)≤R0 n ∧ R0 n≤R n) :
    LogScale P.N R0 1 := by
  have hlow:=hR.div ((P.g_scale H).mul (P.loss_scale H))
  exact LogScale.squeeze H.N_top (by simpa using hlow) hR
    (h0.mono fun _ h=>h.1) (h0.mono fun _ h=>h.2)

theorem g_sigma_ratio (H:P.InRange) :
    Tendsto (fun n=>P.g n*P.sigma n/(P.r n/P.loss n)) atTop (𝓝 1) := by
  apply (P.T0_ratio H).congr'
  filter_upwards [(P.r_scale H).1,(P.g_scale H).1,(P.ell_scale H).1,(P.loss_scale H).1] with n hr hg he hp
  unfold sigma rawT0 T
  field_simp [hr.ne',hg.ne',he.ne',hp.ne']

end Parameters
end SharpSparseBases.WeightedAsymptotic
