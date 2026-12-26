module
public import SharpSparseBases.WeightedLogScale

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic

/-- Source scalar parameters, with d intermediate axes and one last axis.
The current number r, thinning factor A, and multiplicity exponent v may
vary arbitrarily with the input size, subject exactly to source branch bounds. -/
structure Parameters (d:ℕ) where
  N : ℕ→ℝ
  m : ℕ→ℝ
  r : ℕ→ℝ
  Wmax : ℕ→ℝ
  A : ℕ→ℝ
  W : Fin (d+1)→ℕ→ℝ
  v : ℕ→ℕ

namespace Parameters
variable {d:ℕ} (P:Parameters d)

noncomputable def L (n:ℕ) := Real.log (P.N n)
noncomputable def Pi (n:ℕ) := ∏ i,P.W i n
noncomputable def J (n:ℕ) := lowerJ (d+2) (P.N n) (P.m n) (P.Pi n)
noncomputable def g (n:ℕ) : ℝ := (2:ℝ)^(P.v n)
noncomputable def loss (n:ℕ) : ℝ := 32*P.A n*((P.v n:ℝ)+1)^2
noncomputable def rawList (i:Fin (d+1)) (n:ℕ) := P.r n/(P.L n*P.W i n*(P.loss n)^4)
noncomputable def b (i:Fin (d+1)) (n:ℕ) : ℕ := ⌊P.rawList i n⌋₊
noncomputable def ell (n:ℕ) : ℝ := ∏ i:Fin d,(P.b i.castSucc n:ℝ)
noncomputable def T (n:ℕ) : ℝ := P.r n*P.ell n
noncomputable def rawT0 (n:ℕ) := P.T n/(P.g n*P.loss n)
noncomputable def T0 (n:ℕ) : ℕ := ⌊P.rawT0 n⌋₊
noncomputable def w (n:ℕ) := P.J n+(d+2:ℕ)*Real.log (P.m n/P.r n)+Real.log (P.g n)+(4*(d+1)+1:ℕ)*Real.log (P.loss n)
noncomputable def rawK (ε:ℝ) (n:ℕ) := (1-ε)*(d+1:ℕ)*P.L n/((d+2:ℕ)*P.w n)
noncomputable def k (ε:ℝ) (n:ℕ) : ℕ := ⌊P.rawK ε n⌋₊

structure InRange : Prop where
  N_top : Tendsto P.N atTop atTop
  m_pos : ∀ᶠ n in atTop,0<P.m n
  W_range : ∀ i,∀ᶠ n in atTop,1≤P.W i n ∧ P.W i n≤P.Wmax n
  max_ge_one : ∀ᶠ n in atTop,1≤P.Wmax n
  max_scale : LogScale P.N P.Wmax 0
  J_top : Tendsto P.J atTop atTop
  J_small : Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0)
  r_range : ∀ᶠ n in atTop,P.m n/(P.Wmax n*(P.L n)^2)<P.r n ∧ P.r n≤P.m n
  A_ge_one : ∀ᶠ n in atTop,1≤P.A n
  A_small : Tendsto (fun n=>Real.log (P.A n)/P.J n) atTop (𝓝 0)
  no_single : ∀ᶠ n in atTop,P.g n≤(d+2:ℕ)*P.Wmax n*(P.L n)^2

theorem W_scale (H:P.InRange) (i:Fin (d+1)) : LogScale P.N (P.W i) 0 :=
  LogScale.squeeze H.N_top (LogScale.const H.N_top zero_lt_one) H.max_scale
    ((H.W_range i).mono fun _ h=>h.1) ((H.W_range i).mono fun _ h=>h.2)

theorem Pi_scale (H:P.InRange) : LogScale P.N P.Pi 0 := by
  change LogScale P.N (fun n=>∏ i,P.W i n) 0
  simpa using LogScale.prod H.N_top (Finset.univ:Finset (Fin (d+1))) P.W (fun _=>0) (fun i _=>P.W_scale H i)

theorem m_scale (H:P.InRange) : LogScale P.N P.m (1/(d+2:ℕ)) := by
  exact ⟨H.m_pos,log_m_div_L (d+2) (by omega) P.N P.m P.Pi H.N_top H.m_pos (P.Pi_scale H).1
    (P.Pi_scale H).2 H.J_small⟩

theorem r_scale (H:P.InRange) : LogScale P.N P.r (1/(d+2:ℕ)) := by
  have hlower := (P.m_scale H).div (H.max_scale.mul ((LogScale.log H.N_top).pow 2))
  exact LogScale.squeeze H.N_top (by simpa [L] using hlower) (P.m_scale H)
    (H.r_range.mono fun _ h=>h.1.le) (H.r_range.mono fun _ h=>h.2)

theorem g_scale (H:P.InRange) : LogScale P.N P.g 0 := by
  have h := ((LogScale.const H.N_top (show 0<((d+2:ℕ):ℝ) by positivity)).mul H.max_scale).mul ((LogScale.log H.N_top).pow 2)
  apply LogScale.squeeze H.N_top (LogScale.const H.N_top zero_lt_one) (by simpa [L] using h)
  · filter_upwards [] with n
    unfold g
    exact one_le_pow₀ (by norm_num)
  · simpa [L] using H.no_single

theorem v_scale (H:P.InRange) : LogScale P.N (fun n=>(P.v n:ℝ)+1) 0 := by
  apply LogScale.squeeze H.N_top (LogScale.const H.N_top zero_lt_one) (P.g_scale H)
  · filter_upwards [] with n
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · filter_upwards [] with n
    have he : P.v n+1≤2^(P.v n) := by
      induction P.v n with
      | zero => decide
      | succ a ih => rw [pow_succ]; omega
    unfold g
    exact_mod_cast he

theorem A_scale (H:P.InRange) : LogScale P.N P.A 0 := by
  refine ⟨H.A_ge_one.mono (fun _ h=>zero_lt_one.trans_le h),?_⟩
  have h:=H.A_small.mul H.J_small
  apply (show Tendsto (fun n=>Real.log (P.A n)/P.J n*(P.J n/P.L n)) atTop (𝓝 0) by simpa using h).congr'
  filter_upwards [H.J_top.eventually_gt_atTop 0] with n hn
  unfold L
  field_simp [hn.ne']

theorem loss_scale (H:P.InRange) : LogScale P.N P.loss 0 := by
  change LogScale P.N (fun n=>32*P.A n*((P.v n:ℝ)+1)^2) 0
  simpa using ((LogScale.const H.N_top (by norm_num:0<(32:ℝ))).mul (P.A_scale H)).mul ((P.v_scale H).pow 2)

theorem rawList_scale (H:P.InRange) (i:Fin (d+1)) : LogScale P.N (P.rawList i) (1/(d+2:ℕ)) := by
  change LogScale P.N (fun n=>P.r n/(Real.log (P.N n)*P.W i n*(P.loss n)^4)) _
  simpa using (P.r_scale H).div (((LogScale.log H.N_top).mul (P.W_scale H i)).mul ((P.loss_scale H).pow 4))

theorem b_scale (H:P.InRange) (i:Fin (d+1)) : LogScale P.N (fun n=>(P.b i n:ℝ)) (1/(d+2:ℕ)) :=
  (P.rawList_scale H i).floor H.N_top (by positivity)

theorem b_ratio (H:P.InRange) (i:Fin (d+1)) :
    Tendsto (fun n=>(P.b i n:ℝ)/P.rawList i n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp ((P.rawList_scale H i).to_atTop H.N_top (by positivity))

theorem ell_scale (H:P.InRange) : LogScale P.N P.ell ((d:ℝ)/(d+2:ℕ)) := by
  have h:=LogScale.prod H.N_top (Finset.univ:Finset (Fin d)) (fun i n=>(P.b i.castSucc n:ℝ))
    (fun _=>1/(d+2:ℕ):Fin d→ℝ) (fun i _=>P.b_scale H i.castSucc)
  change LogScale P.N (fun n=>∏ i:Fin d,(P.b i.castSucc n:ℝ)) _
  simpa [div_eq_mul_inv] using h

theorem T_scale (H:P.InRange) : LogScale P.N P.T ((d+1:ℕ)/(d+2:ℕ)) := by
  have h: (1:ℝ)/(d+2:ℕ)+(d:ℝ)/(d+2:ℕ)=((d+1:ℕ):ℝ)/(d+2:ℕ) := by push_cast; ring
  rw [←h]
  exact (P.r_scale H).mul (P.ell_scale H)

theorem rawT0_scale (H:P.InRange) : LogScale P.N P.rawT0 ((d+1:ℕ)/(d+2:ℕ)) := by
  change LogScale P.N (fun n=>P.T n/(P.g n*P.loss n)) _
  simpa using (P.T_scale H).div ((P.g_scale H).mul (P.loss_scale H))

theorem T0_scale (H:P.InRange) : LogScale P.N (fun n=>(P.T0 n:ℝ)) ((d+1:ℕ)/(d+2:ℕ)) :=
  (P.rawT0_scale H).floor H.N_top (by positivity)

theorem T0_ratio (H:P.InRange) :
    Tendsto (fun n=>(P.T0 n:ℝ)/P.rawT0 n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp ((P.rawT0_scale H).to_atTop H.N_top (by positivity))


theorem w_ge_J (H:P.InRange) : ∀ᶠ n in atTop,P.J n≤P.w n := by
  filter_upwards [H.r_range,(P.r_scale H).1,H.A_ge_one] with n hr hpos hA
  have h1 : 0≤Real.log (P.m n/P.r n) := Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa using hr.2))
  have hg : 1≤P.g n := by unfold g; exact one_le_pow₀ (by norm_num)
  have hP : 1≤P.loss n := by
    unfold loss
    have hv : 1≤((P.v n:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    nlinarith
  unfold w
  have h2:=Real.log_nonneg hg
  have h3:=Real.log_nonneg hP
  linarith [mul_nonneg (Nat.cast_nonneg (d+2)) h1,mul_nonneg (Nat.cast_nonneg (4*(d+1)+1)) h3]

theorem w_top (H:P.InRange) : Tendsto P.w atTop atTop :=
  tendsto_atTop_mono' _ (P.w_ge_J H) H.J_top

theorem w_small (H:P.InRange) : Tendsto (fun n=>P.w n/P.L n) atTop (𝓝 0) := by
  have hmr := (P.m_scale H).div (P.r_scale H)
  have hmr' : Tendsto (fun n=>Real.log (P.m n/P.r n)/P.L n) atTop (𝓝 0) := by change Tendsto (fun n=>Real.log (P.m n/P.r n)/Real.log (P.N n)) atTop (𝓝 0); simpa using hmr.2
  have hg := (P.g_scale H).2
  have hP := (P.loss_scale H).2
  have ht := ((H.J_small.add (hmr'.const_mul ((d+2:ℕ):ℝ))).add hg).add (hP.const_mul ((4*(d+1)+1:ℕ):ℝ))
  apply (show Tendsto (fun n=>P.J n/P.L n+(d+2:ℕ)*(Real.log (P.m n/P.r n)/P.L n)+
      Real.log (P.g n)/P.L n+(4*(d+1)+1:ℕ)*(Real.log (P.loss n)/P.L n)) atTop (𝓝 0) by simpa [L] using ht).congr'
  filter_upwards [] with n
  unfold w
  simp only [add_div,mul_div_assoc]

theorem rawK_top (H:P.InRange) {ε:ℝ} (he:ε<1) : Tendsto (P.rawK ε) atTop atTop := by
  have hinv : Tendsto (fun n=>P.L n/P.w n) atTop atTop := by
    -- Positivity ensures the inverse tends to positive infinity.
    have hpos : ∀ᶠ n in atTop,0<P.w n/P.L n := by
      filter_upwards [(P.w_top H).eventually_gt_atTop 0,H.N_top.eventually_gt_atTop 1] with n hw hn
      exact div_pos hw (Real.log_pos hn)
    have hnhds : Tendsto (fun n=>P.w n/P.L n) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨P.w_small H,hpos⟩
    simpa [Function.comp_def,one_div,div_eq_mul_inv,mul_comm] using (tendsto_inv_nhdsGT_zero.comp hnhds)
  have hc : 0<(1-ε)*(d+1:ℕ)/(d+2:ℕ) := by positivity
  apply (hinv.const_mul_atTop hc).congr
  intro n
  unfold rawK
  ring

theorem k_top (H:P.InRange) {ε:ℝ} (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (P.rawK_top H he))

theorem k_ratio (H:P.InRange) {ε:ℝ} (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)/P.rawK ε n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (P.rawK_top H he)

theorem k_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    LogScale P.N (fun n=>(P.k ε n:ℝ)) 0 := by
  apply LogScale.squeeze H.N_top (LogScale.const H.N_top zero_lt_one) (LogScale.log H.N_top)
  · exact (P.k_top H he).eventually_ge_atTop 1
  · filter_upwards [(P.w_top H).eventually_ge_atTop 1,H.N_top.eventually_gt_atTop 1] with n hw hn
    have hL := Real.log_pos hn
    have hw' : 0<P.w n := zero_lt_one.trans_le hw
    have hr : 0≤P.rawK ε n := by unfold rawK L; positivity
    refine (Nat.floor_le hr).trans ?_
    unfold rawK
    apply (div_le_iff₀ (by positivity : 0<((d+2:ℕ):ℝ)*P.w n)).mpr
    have h1 : (1-ε)*((d+1:ℕ):ℝ)≤(d+2:ℕ) := by
      calc
        _ ≤ 1*((d+1:ℕ):ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by push_cast; linarith
    have h2 : ((d+2:ℕ):ℝ)≤(d+2:ℕ)*P.w n := by nlinarith
    have h3:=mul_le_mul_of_nonneg_right (h1.trans h2) hL.le
    change _ ≤ P.L n*_
    rw [mul_comm (P.L n)]
    exact h3

noncomputable def gamma (ε:ℝ) : ℝ := ε/(20*(d+2:ℕ))
noncomputable def exceptionalRaw (ε:ℝ) (n:ℕ) : ℝ := P.N n^(ε/(2*(d+2:ℕ)))
noncomputable def exceptional (ε:ℝ) (n:ℕ) : ℕ := ⌈P.exceptionalRaw ε n⌉₊
noncomputable def delta (ε:ℝ) (n:ℕ) : ℝ := P.N n^(-gamma (d:=d) ε)

theorem delta_scale (H:P.InRange) (ε:ℝ) :
    LogScale P.N (P.delta ε) (-gamma (d:=d) ε) := by
  change LogScale P.N (fun n=>P.N n^(-gamma (d:=d) ε)) _
  simpa using (LogScale.self H.N_top).rpow (-gamma (d:=d) ε)

theorem exceptionalRaw_scale (H:P.InRange) (ε:ℝ) :
    LogScale P.N (P.exceptionalRaw ε) (ε/(2*(d+2:ℕ))) := by
  change LogScale P.N (fun n=>P.N n^(ε/(2*(d+2:ℕ)))) _
  simpa using (LogScale.self H.N_top).rpow (ε/(2*(d+2:ℕ)))

theorem exceptional_scale (H:P.InRange) {ε:ℝ} (he:0<ε) :
    LogScale P.N (fun n=>(P.exceptional ε n:ℝ)) (ε/(2*(d+2:ℕ))) := by
  have h := P.exceptionalRaw_scale H ε
  have ht := h.to_atTop H.N_top (by positivity)
  have h2:= (LogScale.const H.N_top (by norm_num:0<(2:ℝ))).mul h
  apply LogScale.squeeze H.N_top h (by simpa using h2)
  · filter_upwards [h.1] with n hn
    exact Nat.le_ceil _
  · filter_upwards [ht.eventually_ge_atTop 1] with n hn
    have hh := Nat.ceil_lt_add_one (show 0≤P.exceptionalRaw ε n by positivity)
    exact hh.le.trans (by linarith)

end Parameters
end SharpSparseBases.WeightedAsymptotic
