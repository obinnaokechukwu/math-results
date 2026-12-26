module
public import SharpSparseBases.WeightedLogScale
public import SharpSparseBases.PrimeParameters
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic
open WeightedAsymptotic
structure Parameters (d : ℕ) where
  N : ℕ→ℕ
  m : ℕ→ℕ
  r : ℕ→ℕ
  R : ℕ→ℕ
  Q : ℕ→ℝ

namespace Parameters
variable {d : ℕ} (P : Parameters d)
abbrev nR (n : ℕ) : ℝ := P.N n
noncomputable def L (n : ℕ) : ℝ := log (P.N n:ℝ)
noncomputable def u (n : ℕ) : ℝ := primeSparseU (d+2) (P.N n) (P.m n)
noncomputable def w (n : ℕ) : ℝ := primeSparseU (d+2) (P.N n) (P.r n)
noncomputable def rawB (n : ℕ) : ℝ := (P.r n:ℝ)/P.L n
noncomputable def b (n : ℕ) : ℕ := ⌊P.rawB n⌋₊
noncomputable def rawK (ε : ℝ) (n : ℕ) : ℝ := (1-ε)*(d+1:ℕ)*P.L n/(((d+2:ℕ):ℝ)^2*P.w n)
noncomputable def k (ε : ℝ) (n : ℕ) : ℕ := ⌊P.rawK ε n⌋₊
noncomputable def B (ε : ℝ) (n : ℕ) : ℕ := P.b n-P.k ε n+1

structure InRange : Prop where
  N_top : Tendsto P.nR atTop atTop
  m_pos : ∀ᶠ n in atTop,0<P.m n
  u_top : Tendsto P.u atTop atTop
  u_small : Tendsto (fun n=>P.u n/P.L n) atTop (𝓝 0)
  r_range : ∀ᶠ n in atTop,(P.m n:ℝ)/(P.L n)^2<(P.r n:ℝ) ∧ P.r n≤P.m n
  R_scale : LogScale P.nR (fun n=>(P.R n:ℝ)) 1
  Q_scale : LogScale P.nR P.Q 0
  Q_ge : ∀ᶠ n in atTop,1≤P.Q n

theorem m_scale (H:P.InRange) : LogScale P.nR (fun n=>(P.m n:ℝ)) (1/(d+2:ℕ)) := by
  have h := sparse_range_lower (by omega : 2≤d+2) P.N P.m H.N_top H.m_pos H.u_top H.u_small
  exact ⟨H.m_pos.mono fun n hp=>by change 0<(P.m n:ℝ); exact_mod_cast hp,
    log_m_div_L (d+2) (by omega) P.nR (fun n=>(P.m n:ℝ)) (fun _=>1) H.N_top h.m_pos h.P_pos h.P_small h.J_small⟩

theorem r_scale (H:P.InRange) : LogScale P.nR (fun n=>(P.r n:ℝ)) (1/(d+2:ℕ)) := by
  apply LogScale.squeeze H.N_top (show LogScale P.nR (fun n=>(P.m n:ℝ)/(P.L n)^2) _ by
    simpa [L] using (P.m_scale H).div ((LogScale.log H.N_top).pow 2)) (P.m_scale H)
  · exact H.r_range.mono fun _ h=>h.1.le
  · exact H.r_range.mono fun _ h=>by exact_mod_cast h.2

theorem w_ge_u (H:P.InRange) : ∀ᶠ n in atTop,P.u n≤P.w n := by
  filter_upwards [H.N_top.eventually_gt_atTop 1,H.m_pos,(P.r_scale H).1,H.r_range] with n hN hm hr hmr
  have hL : 0<log (P.N n:ℝ) := log_pos hN
  have hroot : 0<rootScale (d+2) (P.N n) := by unfold rootScale; positivity
  have hmR : 0<(P.m n:ℝ) := by exact_mod_cast hm
  unfold u w primeSparseU
  apply log_le_log (div_pos (mul_pos hroot hL) hmR)
  exact div_le_div_of_nonneg_left (mul_nonneg hroot.le hL.le) hr (by exact_mod_cast hmr.2)

theorem w_top (H:P.InRange) : Tendsto P.w atTop atTop :=
  tendsto_atTop_mono' _ (P.w_ge_u H) H.u_top

theorem w_small (H:P.InRange) : Tendsto (fun n=>P.w n/P.L n) atTop (𝓝 0) := by
  have h := (P.m_scale H).div (P.r_scale H)
  have h' : Tendsto (fun n=>log ((P.m n:ℝ)/P.r n)/P.L n) atTop (𝓝 0) := by simpa [L] using h.2
  apply (show Tendsto (fun n=>P.u n/P.L n+log ((P.m n:ℝ)/P.r n)/P.L n) atTop (𝓝 0) by simpa using H.u_small.add h').congr'
  filter_upwards [H.N_top.eventually_gt_atTop 1,H.m_pos,(P.r_scale H).1] with n hN hm hr
  have hL : 0<P.L n := log_pos hN
  have hroot : 0<rootScale (d+2) (P.N n) := by unfold rootScale; positivity
  change P.u n/P.L n+log ((P.m n:ℝ)/P.r n)/P.L n=P.w n/P.L n
  unfold w u primeSparseU
  have hL' : 0<log (P.N n:ℝ) := hL
  have hmR : 0<(P.m n:ℝ) := by exact_mod_cast hm
  rw [←add_div,←log_mul (div_pos (mul_pos hroot hL') hmR).ne' (div_pos hmR hr).ne']
  congr 2
  field_simp [show (P.m n:ℝ)≠0 by exact_mod_cast Nat.ne_of_gt hm,hr.ne']

theorem rawB_scale (H:P.InRange) : LogScale P.nR P.rawB (1/(d+2:ℕ)) := by
  change LogScale P.nR (fun n=>(P.r n:ℝ)/log (P.N n:ℝ)) _
  simpa [nR] using (P.r_scale H).div (LogScale.log H.N_top)

theorem b_scale (H:P.InRange) : LogScale P.nR (fun n=>(P.b n:ℝ)) (1/(d+2:ℕ)) :=
  (P.rawB_scale H).floor H.N_top (by positivity)

theorem b_ratio (H:P.InRange) : Tendsto (fun n=>(P.b n:ℝ)/P.rawB n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp ((P.rawB_scale H).to_atTop H.N_top (by positivity))

theorem rawK_top (H:P.InRange) {ε:ℝ} (he:ε<1) : Tendsto (P.rawK ε) atTop atTop := by
  have hp : ∀ᶠ n in atTop,0<P.w n/P.L n := by
    filter_upwards [(P.w_top H).eventually_gt_atTop 0,H.N_top.eventually_gt_atTop 1] with n hw hN
    exact div_pos hw (log_pos hN)
  have hnhds : Tendsto (fun n=>P.w n/P.L n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.w_small H,hp⟩
  have hinv : Tendsto (fun n=>P.L n/P.w n) atTop atTop := by
    simpa [Function.comp_def,one_div,div_eq_mul_inv,mul_comm] using (tendsto_inv_nhdsGT_zero.comp hnhds)
  have hc : 0<(1-ε)*(d+1:ℕ)/((d+2:ℕ):ℝ)^2 := by positivity
  apply (hinv.const_mul_atTop hc).congr
  intro n; unfold rawK; ring

theorem k_top (H:P.InRange) {ε:ℝ} (he:ε<1) : Tendsto (fun n=>(P.k ε n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (P.rawK_top H he))

theorem k_ratio (H:P.InRange) {ε:ℝ} (he:ε<1) : Tendsto (fun n=>(P.k ε n:ℝ)/P.rawK ε n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (P.rawK_top H he)

theorem k_le_L_eventually (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    ∀ᶠ n in atTop,(P.k ε n:ℝ)≤P.L n := by
  filter_upwards [(P.w_top H).eventually_ge_atTop 1,H.N_top.eventually_gt_atTop 1] with n hw hN
  have hL : 0<P.L n := log_pos hN
  have hw' : 0<P.w n := zero_lt_one.trans_le hw
  have hraw : 0≤P.rawK ε n := by unfold rawK; positivity
  refine (Nat.floor_le hraw).trans ?_
  unfold rawK
  apply (div_le_iff₀ (by positivity)).mpr
  have hcoeff : (1-ε)*(d+1:ℕ)≤((d+2:ℕ):ℝ)^2*P.w n := by
    have h1 : (1-ε)*((d+1:ℕ):ℝ)≤((d+1:ℕ):ℝ) := by
      exact (mul_le_mul_of_nonneg_right (show 1-ε≤(1:ℝ) by linarith) (by positivity)).trans_eq (one_mul _)
    have h2 : ((d+1:ℕ):ℝ)≤((d+2:ℕ):ℝ)^2 := by push_cast; nlinarith
    have h3 : ((d+2:ℕ):ℝ)^2≤((d+2:ℕ):ℝ)^2*P.w n :=
      le_mul_of_one_le_right (by positivity) hw
    exact h1.trans (h2.trans h3)
  exact (mul_le_mul_of_nonneg_right hcoeff hL.le).trans_eq (mul_comm _ _)

theorem k_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (fun n=>(P.k ε n:ℝ)) 0 :=
  LogScale.squeeze H.N_top (LogScale.const H.N_top zero_lt_one) (LogScale.log H.N_top)
    ((P.k_top H he).eventually_ge_atTop 1) (P.k_le_L_eventually H he0 he)

theorem k_div_L_zero (H:P.InRange) {ε:ℝ} (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)/P.L n) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (P.w_top H)).const_mul ((1-ε)*(d+1:ℕ)/((d+2:ℕ):ℝ)^2)
  have hraw : Tendsto (fun n=>P.rawK ε n/P.L n) atTop (𝓝 0) := by
    apply (by simpa using h : Tendsto (fun n=>((1-ε)*(d+1:ℕ)/((d+2:ℕ):ℝ)^2)*(P.w n)⁻¹) atTop (𝓝 0)).congr'
    filter_upwards [H.N_top.eventually_gt_atTop 1,(P.w_top H).eventually_gt_atTop 0] with n hN hw
    have hL : 0<P.L n := log_pos hN
    unfold rawK
    field_simp [hL.ne',hw.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hraw
  · filter_upwards [H.N_top.eventually_gt_atTop 1] with n hN
    exact div_nonneg (Nat.cast_nonneg _) (log_pos hN).le
  · filter_upwards [H.N_top.eventually_gt_atTop 1,(P.w_top H).eventually_gt_atTop 0] with n hN hw
    have hL : 0<P.L n := log_pos hN
    exact div_le_div_of_nonneg_right (Nat.floor_le (by unfold rawK; positivity)) hL.le

theorem k_div_b_zero (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)/P.b n) atTop (𝓝 0) :=
  ((P.k_scale H he0 he).div (P.b_scale H)).to_zero H.N_top (by linarith [show 0<(1:ℝ)/(d+2:ℕ) by positivity])

theorem B_ratio (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>(P.B ε n:ℝ)/P.b n) atTop (𝓝 1) := by
  have hb := (P.b_scale H).to_atTop H.N_top (by positivity)
  have h1 := (P.k_div_b_zero H he0 he)
  have h2 : Tendsto (fun n=>(1:ℝ)/(P.b n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hb
  apply (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h1 |>.add h2 : Tendsto (fun n=>1-(P.k ε n:ℝ)/P.b n+1/(P.b n:ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [hb.eventually_gt_atTop 0,h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hb hrat
  have hkb : P.k ε n≤P.b n := by exact_mod_cast ((div_lt_iff₀ hb).mp hrat).le.trans_eq (one_mul _)
  unfold B
  rw [Nat.cast_add,Nat.cast_sub hkb,Nat.cast_one]
  field_simp [hb.ne']

theorem B_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.nR (fun n=>(P.B ε n:ℝ)) (1/(d+2:ℕ)) :=
  LogScale.of_ratio_one H.N_top (P.b_scale H) (Filter.Eventually.of_forall fun n=>by unfold B; positivity) (P.B_ratio H he0 he)

end Parameters
end SharpSparseBases.UnweightedAsymptotic
