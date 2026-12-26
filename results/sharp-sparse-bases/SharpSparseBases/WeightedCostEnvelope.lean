module
public import SharpSparseBases.WeightedCost
public import SharpSparseBases.WeightedOrdinaryEnvelope

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d:ℕ} (P:Parameters d)

noncomputable def stepLog (n:ℕ) := P.J n+(d+2:ℕ)*Real.log (P.m n/P.r n)
noncomputable def stepCharge (ε:ℝ) (n:ℕ) :=
  (1+ε)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n

theorem stepLog_ge_J (H:P.InRange) : ∀ᶠ n in atTop,P.J n≤P.stepLog n := by
  filter_upwards [H.r_range,(P.r_scale H).1] with n hr hp
  unfold stepLog
  have hh := Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hr.2))
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)

theorem w_div_g_eventual (H:P.InRange) {η:ℝ} (hη:0<η) :
    ∀ᶠ n in atTop,P.w n/P.g n≤(1+η)*P.stepLog n := by
  let C := Real.log 2+(4*(d+1)+1:ℕ)*(Real.log 32+2)
  have hC : Tendsto (fun n=>C/P.J n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop H.J_top
  have hcor := hC.add (H.A_small.const_mul ((4*(d+1)+1:ℕ):ℝ))
  have hcor' : Tendsto (fun n=>(Real.log 2+(4*(d+1)+1:ℕ)*(Real.log 32+Real.log (P.A n)+2))/P.J n) atTop (𝓝 0) := by
    apply (show Tendsto (fun n=>C/P.J n+((4*(d+1)+1:ℕ):ℝ)*(Real.log (P.A n)/P.J n)) atTop (𝓝 0) by simpa using hcor).congr
    intro n
    unfold C
    ring
  filter_upwards [hcor'.eventually (gt_mem_nhds hη), H.A_ge_one,H.J_top.eventually_gt_atTop 0,(P.r_scale H).1,H.r_range,P.stepLog_ge_J H]
    with n hc hA hJ hr hrr hbase
  have hc' := (div_lt_iff₀ hJ).mp hc
  have hh := P.w_div_g_bound n hA hJ.le hr hrr.2
  unfold stepLog at hbase ⊢
  nlinarith [mul_le_mul_of_nonneg_left hbase hη.le]

theorem row_price_eventual (H:P.InRange) {ε η:ℝ} (_hε:0<ε) (hε':ε<1) (hη:0<η) :
    ∀ᶠ n in atTop,1/((1-ε)*P.g n*(P.k ε n:ℝ)) ≤
      (1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n := by
  have hfrac: (1/(1+η):ℝ)<1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  filter_upwards [(P.k_ratio H hε').eventually (lt_mem_nhds hfrac),
    P.w_div_g_eventual H hη,(P.w_top H).eventually_gt_atTop 0,
    H.N_top.eventually_gt_atTop 1,(P.k_top H hε').eventually_gt_atTop 0,(P.g_scale H).1,
    (P.rawK_top H hε').eventually_gt_atTop 0] with n hk hwg hw hn hk0 hg hraw
  have hL:0<P.L n:=Real.log_pos hn
  have hka := (lt_div_iff₀ hraw).mp hk
  have h1:1/(P.k ε n:ℝ)≤(1+η)/P.rawK ε n := by
    apply (div_le_div_iff₀ hk0 hraw).mpr
    have hh:=mul_lt_mul_of_pos_right hka (show 0<1+η by positivity)
    field_simp at hh
    linarith
  calc
    _ = 1/((1-ε)*P.g n)*(1/(P.k ε n:ℝ)) := by field_simp [hk0.ne',hg.ne',show 1-ε≠0 by linarith]
    _ ≤ 1/((1-ε)*P.g n)*((1+η)/P.rawK ε n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1+η)/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*(P.w n/P.g n)/P.L n := by unfold rawK;field_simp [hw.ne',hg.ne',hL.ne',show 1-ε≠0 by linarith]
    _ ≤ (1+η)/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*((1+η)*P.stepLog n)/P.L n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwg (by positivity)) hL.le
    _ = _ := by ring

theorem list_price_eventual (H:P.InRange) {ε η:ℝ} (hε:0<ε) (hη:0<η) :
    ∀ᶠ n in atTop,((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤
      η*P.J n/P.L n*(ε^2*P.r n/(32*(P.loss n)^2)) := by
  have hbound : ∀ᶠ n in atTop,32*((d+1:ℕ):ℝ)/ε^2≤η*P.J n :=
    (H.J_top.const_mul_atTop hη).eventually_ge_atTop _
  filter_upwards [hbound,H.N_top.eventually_gt_atTop 1,(P.r_scale H).1,H.A_ge_one,H.J_top.eventually_gt_atTop 0]
    with n hh hn hr hA hJ
  have hP:1≤P.loss n := by
    unfold loss
    have hv:1≤((P.v n:ℝ)+1)^2:=one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    nlinarith
  have hL:0<P.L n:=Real.log_pos hn
  have he2:0<ε^2:=by positivity
  have hP2:1≤P.loss n^2:=one_le_pow₀ hP
  have hh' := (div_le_iff₀ he2).mp hh
  have hprod : 32*((d+1:ℕ):ℝ)≤η*P.J n*ε^2*P.loss n^2 :=
    hh'.trans (le_mul_of_one_le_right (by positivity) hP2)
  apply (div_le_iff₀ (by positivity : 0<P.L n*(P.loss n)^4)).mpr
  have hh'' := mul_le_mul_of_nonneg_right hprod (show 0≤P.r n/32 by positivity)
  field_simp [hL.ne',show P.loss n≠0 by linarith] at *
  nlinarith

end SharpSparseBases.WeightedAsymptotic.Parameters
