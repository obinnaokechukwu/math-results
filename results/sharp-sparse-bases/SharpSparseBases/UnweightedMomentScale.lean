module
public import SharpSparseBases.UnweightedHitScale
public import SharpSparseBases.UnweightedLocalUpper
public import SharpSparseBases.FiniteFiftyParameters

@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic.Parameters
open WeightedAsymptotic
variable {d : ℕ} (P : Parameters d)

noncomputable def muLower (ε : ℝ) (n : ℕ) : ℝ :=
  (P.R n:ℝ)*(P.k ε n:ℝ)/P.r n*(P.N n:ℝ)^(-(1-ε)*(d+1:ℕ)/(d+2:ℕ))

theorem muLower_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (P.muLower ε) (ε*(d+1:ℕ)/(d+2:ℕ)) := by
  have h := ((H.R_scale.mul (P.k_scale H he0 he)).div (P.r_scale H)).mul
    ((LogScale.self H.N_top).rpow (-(1-ε)*(d+1:ℕ)/(d+2:ℕ)))
  change LogScale P.nR (fun n=>(P.R n:ℝ)*(P.k ε n:ℝ)/P.r n*(P.N n:ℝ)^(-(1-ε)*(d+1:ℕ)/(d+2:ℕ))) _
  convert h using 1
  field_simp [show ((d+2:ℕ):ℝ)≠0 by positivity]
  push_cast
  ring

theorem mu_lower_eventually (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    ∀ᶠ n in atTop,P.muLower ε n≤P.mu ε n := by
  filter_upwards [P.B_hit_ge_exp H he0 he,(P.k_scale H he0 he).1,(P.b_scale H).1,
    (P.k_div_b_zero H he0 he).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    H.N_top.eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp H.N_top).eventually_ge_atTop 1,(P.w_top H).eventually_gt_atTop 0,
    (P.k_div_L_zero H he).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (P.r_scale H).1,H.R_scale.1,H.r_range] with n hit hk hb hkb' hn hL1 hw hkL hr hR hrr
  have hk0 : 0<P.k ε n := by exact_mod_cast hk
  have hkb : P.k ε n≤P.b n := by exact_mod_cast ((div_lt_iff₀ hb).mp hkb').le.trans_eq (one_mul _)
  have hL : 0<P.L n := log_pos hn
  have hkr : P.k ε n≤P.r n := by
    have hraw : 0≤P.rawB n := by unfold rawB; positivity
    have hh : (P.b n:ℝ)≤P.r n := (Nat.floor_le hraw).trans (div_le_self (Nat.cast_nonneg _) hL1)
    exact hkb.trans (by exact_mod_cast hh)
  have hchoose := FiniteFifty.marked_choose_lower hk0 hkr
  have hfall : (P.B ε n:ℝ)^(P.k ε n) ≤ ((P.b n).descFactorial (P.k ε n):ℝ) := by
    unfold B
    have heq : P.b n-P.k ε n+1=P.b n+1-P.k ε n := by omega
    rw [heq]
    exact_mod_cast Nat.pow_sub_le_descFactorial (P.b n) (P.k ε n)
  have hN : 0<(P.N n:ℝ) := by linarith
  have hlower : (P.R n:ℝ)*(P.k ε n:ℝ)/P.r n *
      ((P.r n:ℝ)*(P.B ε n:ℝ)^(d+1)/((P.k ε n:ℝ)*P.N n))^(P.k ε n) ≤ P.mu ε n := by
    unfold mu
    have h1 := mul_le_mul hchoose (pow_le_pow_left₀ (by positivity) hfall (d+1))
      (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity : 0≤(P.N n:ℝ)^(P.k ε n))) (Nat.cast_nonneg (P.R n))
    convert h2 using 1
    simp only [div_pow,mul_pow,←pow_mul]
    rw [show (d+1)*P.k ε n=P.k ε n*(d+1) by rw [Nat.mul_comm]]
    field_simp [hk.ne',hr.ne',hN.ne']
  have hpow : exp (-((d+2:ℕ):ℝ)*P.w n)^(P.k ε n)≤
      ((P.r n:ℝ)*(P.B ε n:ℝ)^(d+1)/((P.k ε n:ℝ)*P.N n))^(P.k ε n) :=
    pow_le_pow_left₀ (exp_nonneg _) hit _
  have hprice : (P.k ε n:ℝ)*((d+2:ℕ):ℝ)*P.w n ≤ (1-ε)*(d+1:ℕ)*P.L n/(d+2:ℕ) := by
    have hraw : 0≤P.rawK ε n := by unfold rawK; positivity
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le hraw) (show 0≤((d+2:ℕ):ℝ)*P.w n by positivity)
    rw [←mul_assoc] at h
    refine h.trans_eq ?_
    unfold rawK
    field_simp [hw.ne']
  have hexp : (P.N n:ℝ)^(-(1-ε)*(d+1:ℕ)/(d+2:ℕ)) ≤
      exp (-((d+2:ℕ):ℝ)*P.w n)^(P.k ε n) := by
    rw [rpow_def_of_pos hN,←Real.exp_natCast_mul]
    apply exp_le_exp.mpr
    change P.L n*(-(1-ε)*(d+1:ℕ)/(d+2:ℕ))≤(P.k ε n:ℝ)*(-((d+2:ℕ):ℝ)*P.w n)
    convert neg_le_neg hprice using 1 <;> ring
  exact (mul_le_mul_of_nonneg_left (hexp.trans hpow) (by positivity)).trans hlower

end SharpSparseBases.UnweightedAsymptotic.Parameters
