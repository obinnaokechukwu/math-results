module
public import SharpSparseBases.WeightedParameters

@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases.WeightedAsymptotic
namespace Parameters
variable {d:ℕ} (P:Parameters d)

theorem prod_tendsto_one {ι:Type*} (S:Finset ι) (f:ι→ℕ→ℝ)
    (h:∀i∈S,Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun n=>∏ i∈S,f i n) atTop (𝓝 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simpa only [Finset.prod_insert hi,one_mul] using (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

noncomputable def hits (n:ℕ) : ℝ := (P.b (Fin.last d) n:ℝ)*(P.T0 n:ℝ)/P.N n

theorem rawList_prod (n:ℕ) :
    (∏ i,P.rawList i n)=P.r n^(d+1)/(P.L n^(d+1)*P.Pi n*P.loss n^(4*(d+1))) := by
  unfold rawList Pi
  simp only [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]

theorem ideal_hit_identity (H:P.InRange) : ∀ᶠ n in atTop,
    P.r n*(∏ i,P.rawList i n)/(P.N n*P.g n*P.loss n)=P.L n*Real.exp (-P.w n) := by
  filter_upwards [H.N_top.eventually_gt_atTop 1,H.m_pos,(P.r_scale H).1,(P.Pi_scale H).1,
    (P.g_scale H).1,(P.loss_scale H).1] with n hN hm hr hPi hg hP
  have hL : 0<P.L n := Real.log_pos hN
  rw [P.rawList_prod]
  unfold w J lowerJ
  rw [neg_add,neg_add,neg_add,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_neg,
    Real.exp_neg,Real.exp_neg,Real.exp_neg,Real.exp_log (show 0<P.N n*(Real.log (P.N n))^(d+2)*P.Pi n/P.m n^(d+2) by have hn:0<P.N n:=zero_lt_one.trans hN; have hl:=Real.log_pos hN; positivity)]
  rw [Real.exp_log hg]
  have hmr : 0<P.m n/P.r n := div_pos hm hr
  -- Natural multipliers of logarithms give exact powers.
  rw [Real.exp_natCast_mul,Real.exp_log hmr,Real.exp_natCast_mul,Real.exp_log hP]
  unfold L at *
  simp only [div_pow,inv_div]
  rw [pow_succ (P.r n),pow_succ (P.loss n)]
  field_simp [hL.ne',hr.ne',hm.ne',hPi.ne',hg.ne',hP.ne',show P.N n≠0 by linarith]
  ring

theorem hit_ratio_identity (H:P.InRange) : ∀ᶠ n in atTop,
    P.hits n/(P.L n*Real.exp (-P.w n)) =
    ((P.T0 n:ℝ)/P.rawT0 n)*∏ i,(P.b i n:ℝ)/P.rawList i n := by
  filter_upwards [P.ideal_hit_identity H, H.N_top.eventually_gt_atTop 1,(P.r_scale H).1,
    (P.g_scale H).1,(P.loss_scale H).1,
    (P.rawT0_scale H).1,Filter.eventually_all.mpr (fun i=> (P.rawList_scale H i).1)] with n hid hN hr hg hP hraw hall
  have hL : 0<P.L n:=Real.log_pos hN
  rw [←hid,Finset.prod_div_distrib]
  have heq : (∏ i,(P.b i n:ℝ))=P.ell n*(P.b (Fin.last d) n:ℝ) := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [heq]
  unfold hits rawT0 T
  have hell : 0<P.ell n := by
    have h : 0<P.r n*P.ell n/(P.g n*P.loss n) := hraw
    by_contra! hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le hh) (by positivity))) h
  have hprod : (∏ i,P.rawList i n)≠0 := (Finset.prod_pos fun i _=>hall i).ne'
  field_simp [hL.ne',hr.ne',hell.ne',hg.ne',hP.ne',hprod,show P.N n≠0 by linarith]

theorem hits_ratio (H:P.InRange) :
    Tendsto (fun n=>P.hits n/(P.L n*Real.exp (-P.w n))) atTop (𝓝 1) := by
  have h:= (P.T0_ratio H).mul (prod_tendsto_one (Finset.univ:Finset (Fin (d+1))) (fun i n=>(P.b i n:ℝ)/P.rawList i n)
    (fun i _=>P.b_ratio H i))
  exact (show Tendsto _ atTop (𝓝 (1:ℝ)) by simpa using h).congr' (Filter.EventuallyEq.symm (P.hit_ratio_identity H))

theorem k_div_L_zero (H:P.InRange) {ε:ℝ} (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)/P.L n) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp (P.w_top H)
  have hc := ht.const_mul ((1-ε)*(d+1:ℕ)/(d+2:ℕ))
  have heq : ∀ᶠ n in atTop, P.rawK ε n/P.L n = ((1-ε)*(d+1:ℕ)/(d+2:ℕ))*(P.w n)⁻¹ := by
    filter_upwards [H.N_top.eventually_gt_atTop 1,(P.w_top H).eventually_gt_atTop 0] with n hn hw
    unfold rawK
    unfold L
    field_simp [(Real.log_pos hn).ne',hw.ne']
  have hraw := (show Tendsto _ atTop (𝓝 (0:ℝ)) by simpa [Function.comp_def] using hc).congr' (Filter.EventuallyEq.symm heq)
  apply (show Tendsto (fun n=>(P.k ε n:ℝ)/P.rawK ε n*(P.rawK ε n/P.L n)) atTop (𝓝 (0:ℝ)) by
    simpa using (P.k_ratio H he).mul hraw).congr'
  filter_upwards [(P.rawK_top H he).eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

theorem k_div_b_zero (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)/(P.b (Fin.last d) n:ℝ)) atTop (𝓝 0) := by
  apply LogScale.to_zero H.N_top ((P.k_scale H he0 he).div (P.b_scale H (Fin.last d)))
  simp
  positivity

noncomputable def B (ε:ℝ) (n:ℕ) : ℕ := P.b (Fin.last d) n-P.k ε n+1

theorem B_ratio (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    Tendsto (fun n=>(P.B ε n:ℝ)/(P.b (Fin.last d) n:ℝ)) atTop (𝓝 1) := by
  have hb := (P.b_scale H (Fin.last d)).to_atTop H.N_top (by positivity)
  have hratio := P.k_div_b_zero H he0 he
  have hle : ∀ᶠ n in atTop,P.k ε n≤P.b (Fin.last d) n := by
    filter_upwards [hratio.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),hb.eventually_gt_atTop 0] with n hq hb
    exact_mod_cast (show (P.k ε n:ℝ)≤P.b (Fin.last d) n by simpa using ((div_lt_iff₀ hb).mp hq).le)
  have hi : Tendsto (fun n=>1/(P.b (Fin.last d) n:ℝ)) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hb
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub hratio).add hi
  apply (show Tendsto (fun n=>1-(P.k ε n:ℝ)/(P.b (Fin.last d) n:ℝ)+1/(P.b (Fin.last d) n:ℝ)) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [hle,hb.eventually_gt_atTop 0] with n hle hb
  unfold B
  rw [Nat.cast_add,Nat.cast_sub hle]
  field_simp [hb.ne']; norm_num

theorem B_scale (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) : LogScale P.N
    (fun n=>(P.B ε n:ℝ)) (1/(d+2:ℕ)) :=
  LogScale.of_ratio_one H.N_top (P.b_scale H (Fin.last d))
    (Filter.Eventually.of_forall (fun n=>by unfold B; positivity)) (P.B_ratio H he0 he)

theorem B_hit_ge_exp (H:P.InRange) {ε:ℝ} (he0:0≤ε) (he:ε<1) :
    ∀ᶠ n in atTop, (P.B ε n:ℝ)*((P.T0 n:ℝ)/P.N n)/(P.k ε n:ℝ)≥Real.exp (-P.w n) := by
  have hleft := (P.B_ratio H he0 he).mul (P.hits_ratio H)
  have hratio : Tendsto (fun n=>(P.B ε n:ℝ)/(P.b (Fin.last d) n:ℝ)*
    (P.hits n/(P.L n*Real.exp (-P.w n)))) atTop (𝓝 1) := by simpa using hleft
  filter_upwards [hratio.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)),
    (P.k_div_L_zero H he).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    H.N_top.eventually_gt_atTop 1,(P.k_top H he).eventually_gt_atTop 0,
    ((P.b_scale H (Fin.last d)).to_atTop H.N_top (by positivity)).eventually_gt_atTop 0] with n h1 h2 hn hk hb
  have hL : 0<P.L n:=Real.log_pos hn
  have hexp := Real.exp_pos (-P.w n)
  have h1' := (lt_div_iff₀ (mul_pos hL hexp)).mp (show (1/2:ℝ)<(P.B ε n:ℝ)/(P.b (Fin.last d) n:ℝ)*P.hits n/(P.L n*Real.exp (-P.w n)) by
    rw [mul_div_assoc]; exact h1)
  unfold hits at h1'
  have hprod: (P.B ε n:ℝ)/(P.b (Fin.last d) n:ℝ)*((P.b (Fin.last d) n:ℝ)*(P.T0 n:ℝ)/P.N n) =
      (P.B ε n:ℝ)*((P.T0 n:ℝ)/P.N n) := by field_simp [hb.ne']
  rw [hprod] at h1'
  have h2' := (div_lt_iff₀ hL).mp h2
  apply (le_div_iff₀ hk).mpr
  nlinarith [mul_lt_mul_of_pos_right h2' hexp]

end Parameters
end SharpSparseBases.WeightedAsymptotic
