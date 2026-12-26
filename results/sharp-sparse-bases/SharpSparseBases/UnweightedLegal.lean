module
public import SharpSparseBases.UnweightedPrice
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases.UnweightedAsymptotic.Parameters
open WeightedAsymptotic
variable {d : ℕ} (P:Parameters d)

noncomputable def budget (ε η : ℝ) (n:ℕ) :=
  (1/(1-ε)^2+η)*((d+2:ℕ):ℝ)^2/(d+1:ℕ)*P.w n/P.L n

theorem budget_limit (H:P.InRange) {ε η:ℝ} (he:ε<1) :
    Tendsto (fun n=>(P.k ε n:ℝ)*P.budget ε η n) atTop
      (𝓝 ((1/(1-ε)^2+η)*(1-ε))) := by
  have ht := (P.k_ratio H he).const_mul ((1/(1-ε)^2+η)*(1-ε))
  apply (by simpa using ht : Tendsto (fun n=>((1/(1-ε)^2+η)*(1-ε))*((P.k ε n:ℝ)/P.rawK ε n)) atTop
      (𝓝 ((1/(1-ε)^2+η)*(1-ε)))).congr'
  filter_upwards [H.N_top.eventually_gt_atTop 1,(P.w_top H).eventually_gt_atTop 0] with n hn hw
  have hL : 0<P.L n := log_pos hn
  unfold budget rawK
  field_simp [hw.ne',hL.ne',show 1-ε≠0 by linarith]

theorem prices_legal (H:P.InRange) {ε η W : ℝ} (he0:0<ε) (he:ε<1) (hη:0<η) (hW:1≤W) :
    ∀ᶠ n in atTop, P.pivotPrice ε W n≤P.budget ε η n ∧
      P.samplePrice ε W n≤P.budget ε η n := by
  let a := (1/(1-ε):ℝ)
  let b := (1/(1-ε)^2+η)*(1-ε)
  have hab : a<b := by
    unfold a b
    have he1 : 0<1-ε := by linarith
    have hh : 1/(1-ε)^2*(1-ε)=1/(1-ε) := by field_simp
    rw [add_mul,hh]
    linarith only [mul_pos hη he1]
  have ha : 0<a := by unfold a; positivity
  have hm : a<(a+b)/2 := by linarith
  have hm' : (a+b)/2<b := by linarith
  filter_upwards [(P.pivot_price_zero H he0 he hW).eventually (gt_mem_nhds (show 0<(a+b)/2 by linarith)),
    (P.sample_price_limit H he0 he hW).eventually (gt_mem_nhds hm),
    (P.budget_limit H (η:=η) he).eventually (lt_mem_nhds hm'),(P.k_scale H he0.le he).1] with n hp hg hb hk
  exact ⟨le_of_mul_le_mul_left (hp.le.trans hb.le) hk,le_of_mul_le_mul_left (hg.le.trans hb.le) hk⟩

theorem finite_parameters_legal (H:P.InRange) {ε:ℝ} (he0:0<ε) (he:ε<1) :
    ∀ᶠ n in atTop,0<P.k ε n ∧ P.k ε n≤P.b n ∧ P.k ε n≤P.r n ∧ 2≤P.r n ∧
      1≤P.Q n ∧ 0<P.threshold ε n ∧ 0<P.C ε n ∧ P.C ε n≤2 ∧
      0<P.pivotRows ε n ∧ (P.pivotRows ε n:ℝ)≤(P.exceptional ε n:ℝ)*P.threshold ε n/(2*P.r n) := by
  filter_upwards [(P.k_scale H he0.le he).1,(P.b_scale H).1,(P.k_div_b_zero H he0.le he).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)),(P.r_scale H).1,
    ((P.r_scale H).to_atTop H.N_top (by positivity)).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp H.N_top).eventually_ge_atTop 1,H.Q_ge,
    (P.threshold_scale H he0.le he).1,P.C_legal H he0 he,P.pivot_rows_legal H he0 he] with n hk hb hkb hr hr2 hl hQ hH hC hs
  have hkb' : P.k ε n≤P.b n := by exact_mod_cast ((div_lt_iff₀ hb).mp hkb).le.trans_eq (one_mul _)
  change 1≤P.L n at hl
  have hraw : 0≤P.rawB n := by unfold rawB; exact div_nonneg (Nat.cast_nonneg _) (by linarith : 0≤P.L n)
  have hbr : (P.b n:ℝ)≤P.r n := (Nat.floor_le hraw).trans (div_le_self (Nat.cast_nonneg _) hl)
  exact ⟨by exact_mod_cast hk,hkb',hkb'.trans (by exact_mod_cast hbr),by exact_mod_cast hr2,hQ,hH,hC.1,hC.2,hs.1,hs.2⟩

end SharpSparseBases.UnweightedAsymptotic.Parameters
