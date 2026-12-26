module
public import SharpSparseBases.WeightedUniformity
public import SharpSparseBases.WeightedCompleteStep
public import SharpSparseBases.WeightedTelescope

@[expose] public section
open Filter Topology
namespace SharpSparseBases.WeightedAsymptotic
namespace Parameters
variable {d:ℕ} (P:Parameters d)

structure Current where
  r : ℝ
  A : ℝ
  v : ℕ

def withCurrent (f:ℕ→Current) : Parameters d :=
  {P with r:=fun n=>(f n).r, A:=fun n=>(f n).A, v:=fun n=>(f n).v}

structure FixedRange (Amax:ℕ→ℝ) : Prop where
  N_top : Tendsto P.N atTop atTop
  m_pos : ∀ᶠ n in atTop,0<P.m n
  W_range : ∀i,∀ᶠ n in atTop,1≤P.W i n ∧ P.W i n≤P.Wmax n
  max_ge_one : ∀ᶠ n in atTop,1≤P.Wmax n
  max_scale : LogScale P.N P.Wmax 0
  J_top : Tendsto P.J atTop atTop
  J_small : Tendsto (fun n=>P.J n/P.L n) atTop (𝓝 0)
  Amax_ge_one : ∀ᶠ n in atTop,1≤Amax n
  Amax_small : Tendsto (fun n=>Real.log (Amax n)/P.J n) atTop (𝓝 0)

def allowed (Amax:ℕ→ℝ) (n:ℕ) (s:Current) : Prop :=
  P.m n/(P.Wmax n*(P.L n)^2)<s.r ∧ s.r≤P.m n ∧
  1≤s.A ∧ s.A≤Amax n ∧ (2:ℝ)^s.v≤(d+2:ℕ)*P.Wmax n*(P.L n)^2

theorem allowed_exists (Amax:ℕ→ℝ) (H:P.FixedRange Amax) :
    ∀ᶠ n in atTop,∃s:Current,P.allowed Amax n s := by
  filter_upwards [H.m_pos,H.max_ge_one,H.N_top.eventually_gt_atTop (Real.exp 2),H.Amax_ge_one] with n hm hW hn hA
  have hL:2<P.L n := by
    have hh:=Real.log_lt_log (Real.exp_pos 2) hn
    rwa [Real.log_exp] at hh
  refine ⟨⟨P.m n,1,0⟩,?_,le_rfl,le_rfl,hA,?_⟩
  · apply (div_lt_iff₀ (by positivity)).mpr
    have hden:1<P.Wmax n*(P.L n)^2 := by nlinarith [mul_le_mul_of_nonneg_right hW (sq_nonneg (P.L n))]
    simpa using (mul_lt_mul_of_pos_left hden hm)
  · simp only [pow_zero]
    have h2:1≤(P.L n)^2 := by nlinarith
    have hh := mul_le_mul hW h2 (by positivity) (by positivity)
    have hd:1≤((d+2:ℕ):ℝ):=by exact_mod_cast (show 1≤d+2 by omega)
    nlinarith [mul_le_mul hd hh (by positivity) (by positivity)]

theorem inRange_withCurrent (Amax:ℕ→ℝ) (H:P.FixedRange Amax)
    (f:ℕ→Current) (hf:∀ᶠ n in atTop,P.allowed Amax n (f n)) :
    (P.withCurrent f).InRange := by
  refine ⟨H.N_top,H.m_pos,H.W_range,H.max_ge_one,H.max_scale,H.J_top,H.J_small,?_,?_,?_,?_⟩
  · exact hf.mono fun _ h=>⟨h.1,h.2.1⟩
  · exact hf.mono fun _ h=>h.2.2.1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) H.Amax_small
    · filter_upwards [hf,H.J_top.eventually_gt_atTop 0] with n hn hj
      exact div_nonneg (Real.log_nonneg hn.2.2.1) hj.le
    · filter_upwards [hf,H.J_top.eventually_gt_atTop 0] with n hn hj
      exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hn.2.2.1) hn.2.2.2.1) hj.le
  · exact hf.mono fun _ h=>h.2.2.2.2

noncomputable def rowLower (R:ℕ→ℝ) (n:ℕ) := R n/(P.g n*P.loss n)

def AllEnvelopes (R Q:ℕ→ℝ) (ε η:ℝ) (n:ℕ) : Prop :=
  P.GridEnvelope Q n ∧ P.PivotEnvelope ε η n ∧
  P.OrdinaryEnvelope (P.rowLower R) ε n ∧ 0<P.rowLower R n ∧
  0<P.exceptional ε n ∧ 0<P.loss n ∧ 0<P.L n ∧ 0<P.J n ∧
  P.J n≤P.stepLog n ∧
  1/((1-ε)*P.g n*(P.k ε n:ℝ))≤(1+η)^2/(1-ε)^2*((d+2:ℕ):ℝ)/(d+1:ℕ)*P.stepLog n/P.L n ∧
  ((d+1:ℕ):ℝ)*P.r n/(P.L n*(P.loss n)^4)≤η*P.J n/P.L n*(ε^2*P.r n/(32*(P.loss n)^2))

theorem allEnvelopes_eventual (H:P.InRange) (R Q:ℕ→ℝ) (hR:LogScale P.N R 1)
    (hQ:LogScale P.N Q 0) {ε η:ℝ} (hε:0<ε) (hε':ε<1/4) (hη:0<η) :
    ∀ᶠ n in atTop,P.AllEnvelopes R Q ε η n := by
  have hR0 : LogScale P.N (P.rowLower R) 1 := by
    change LogScale P.N (fun n=>R n/(P.g n*P.loss n)) 1
    simpa using hR.div ((P.g_scale H).mul (P.loss_scale H))
  filter_upwards [P.gridEnvelope_eventual H Q hQ,P.pivotEnvelope_eventual H hε hε' hη,
    P.ordinaryEnvelope_eventual H hR0 hε (by linarith),hR0.1,
    (P.exceptional_scale H hε).1,(P.loss_scale H).1,(LogScale.log H.N_top).1,
    H.J_top.eventually_gt_atTop 0,P.stepLog_ge_J H,P.row_price_eventual H hε (by linarith) hη,
    P.list_price_eventual H hε hη] with n hg hp ho hr hs hl hL hJ hstep hrow hlist
  exact ⟨hg,hp,ho,hr,by exact_mod_cast hs,hl,hL,hJ,hstep,hrow,hlist⟩

/-- All scalar envelopes are simultaneous across every permitted current
request count, thinning factor, and multiplicity class. -/
theorem allEnvelopes_uniform (Amax R Q:ℕ→ℝ) (H:P.FixedRange Amax)
    (hR:LogScale P.N R 1) (hQ:LogScale P.N Q 0) {ε η:ℝ}
    (hε:0<ε) (hε':ε<1/4) (hη:0<η) :
    ∀ᶠ n in atTop,∀s:Current,P.allowed Amax n s→
      (P.withCurrent (fun _=>s)).AllEnvelopes R Q ε η n := by
  let _ : Nonempty Current:=⟨⟨0,1,0⟩⟩
  apply eventual_uniform_choice' (P.allowed Amax)
    (fun n s=>(P.withCurrent (fun _=>s)).AllEnvelopes R Q ε η n) (P.allowed_exists Amax H)
  intro f hf
  exact (P.withCurrent f).allEnvelopes_eventual (P.inRange_withCurrent Amax H f hf)
    R Q hR hQ hε hε' hη

end Parameters
end SharpSparseBases.WeightedAsymptotic
