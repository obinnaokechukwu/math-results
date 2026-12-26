module
public import SharpSparseBases.WeightedMarkedError

@[expose] public section
open Filter Topology
namespace SharpSparseBases.WeightedAsymptotic.Parameters
variable {d:ℕ} (P:Parameters d)

def OrdinaryEnvelope (R0:ℕ→ℝ) (ε:ℝ) (n:ℕ) : Prop :=
  2≤P.k ε n ∧ P.k ε n≤P.b (Fin.last d) n ∧ 0<P.T0 n ∧ 0<P.ell n ∧
  0<P.mu R0 ε n ∧ P.momentRatio R0 ε n≤2 ∧
  (Nat.choose (P.k ε n) 2:ℝ)*2*P.g n*P.ell n/(P.T0 n:ℝ)≤1/2 ∧
  P.r n/(2*P.loss n)≤P.g n*P.sigma n

theorem ordinaryEnvelope_eventual (H:P.InRange) {R0:ℕ→ℝ} (hR:LogScale P.N R0 1)
    {ε:ℝ} (hε:0<ε) (hε':ε<1) :
    ∀ᶠ n in atTop,P.OrdinaryEnvelope R0 ε n := by
  have hb := (P.b_scale H (Fin.last d)).to_atTop H.N_top (by positivity)
  have hk := P.k_top H hε'
  have hratio := P.k_div_b_zero H hε.le hε'
  have hl := P.muLower_scale H hR hε.le hε'
  filter_upwards [hk.eventually_ge_atTop 2,hb.eventually_gt_atTop 0,
    hratio.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),(P.T0_scale H).1,
    (P.ell_scale H).1,hl.1,P.mu_lower_eventually H hR hε.le hε',
    (P.momentRatio_one H hR hε hε').eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    P.penalty_half_eventually H hε.le hε',
    (P.g_sigma_ratio H).eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)),
    (P.r_scale H).1,(P.loss_scale H).1] with n hk hb hrat ht he hl hm hmoment hp hcov hr hP
  refine ⟨by exact_mod_cast hk,?_,by exact_mod_cast ht,he,hl.trans_le hm,hmoment.le,hp,?_⟩
  · exact_mod_cast (show (P.k ε n:ℝ)≤P.b (Fin.last d) n by simpa using ((div_lt_iff₀ hb).mp hrat).le)
  · have hh := (lt_div_iff₀ (div_pos hr hP)).mp hcov
    apply le_of_lt
    convert hh using 1
    ring

theorem momentRatio_mono (ε:ℝ) (n:ℕ) {R0 R1:ℕ→ℝ} (hR:0<R0 n)
    (hle:R0 n≤R1 n) (hm:0<P.mu R0 ε n) (hn:0≤P.N n) (hr:0≤P.r n) :
    P.momentRatio R1 ε n≤P.momentRatio R0 ε n := by
  have hμ : P.mu R0 ε n≤P.mu R1 ε n := by
    unfold mu
    have hfactor : 0≤(P.k ε n:ℝ)*((P.b (Fin.last d) n).choose (P.k ε n):ℝ)*(P.ell n/P.N n)*
      ((P.T0 n:ℝ)/P.N n)^(P.k ε n-1) := by
      have h := hm
      unfold mu at h
      by_contra! hn
      nlinarith [mul_neg_of_pos_of_neg hR hn]
    calc
      _ = R0 n*((P.k ε n:ℝ)*((P.b (Fin.last d) n).choose (P.k ε n):ℝ)*(P.ell n/P.N n)*
        ((P.T0 n:ℝ)/P.N n)^(P.k ε n-1)) := by ring
      _ ≤ R1 n*_ := mul_le_mul_of_nonneg_right hle hfactor
      _ = _ := by ring
  unfold momentRatio
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply add_le_add_right
    apply div_le_div_of_nonneg_left _ hR hle
    unfold ordinaryError tau ell
    positivity
  · exact div_le_div_of_nonneg_left (by unfold badDebit; positivity) hm hμ

end SharpSparseBases.WeightedAsymptotic.Parameters
