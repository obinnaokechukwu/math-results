module
public import SharpSparseBases.CountingLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The actual logarithmic lower-count asymptotic
Section 2: real logarithmic expansion and the natural budget floor. -/
@[expose] public section
open Filter Topology
open scoped BigOperators
namespace SharpSparseBases

noncomputable def lowerJ (h : ℕ) (N m P : ℝ) : ℝ :=
  Real.log (N*(Real.log N)^h*P/m^h)

noncomputable def lowerCoeff (h : ℕ) (ε : ℝ) : ℝ :=
  (1-ε)*h/(h-1:ℕ)

noncomputable def lowerRawBudget (h : ℕ) (ε N m P : ℝ) : ℝ :=
  lowerCoeff h ε*m*lowerJ h N m P/Real.log N

noncomputable def lowerBudget (h : ℕ) (ε N m P : ℝ) : ℕ :=
  ⌊lowerRawBudget h ε N m P⌋₊

noncomputable def lowerBoundExpression (h : ℕ) (N m P : ℝ) (q : ℕ) : ℝ :=
  ((q:ℝ)+1)*(Real.exp 1*h*N/q)^q*Real.rpow ((q:ℝ)^h/(N*P)) m

theorem lowerCoeff_pos {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1) :
    0<lowerCoeff h ε := by
  unfold lowerCoeff
  exact div_pos (mul_pos (sub_pos.mpr he) (by exact_mod_cast (show 0<h by omega)))
    (by exact_mod_cast (show 0<h-1 by omega))

theorem lowerJ_log_identity (h : ℕ) {N m P : ℝ} (hN : 1<N) (hm : 0<m) (hP : 0<P) :
    lowerJ h N m P=Real.log N+h*Real.log (Real.log N)+Real.log P-h*Real.log m := by
  have hL := Real.log_pos hN
  unfold lowerJ
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hP.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]

private theorem log_div_self_atTop : Tendsto (fun x : ℝ ↦ Real.log x/x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- Actual m logarithm in the manuscript range; derived from J, not an
assumption of the asymptotic exponent. -/
theorem log_m_div_L (h : ℕ) (hh : 2≤h)
    (N m P : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n) (hP : ∀ᶠ n in atTop,0<P n)
    (hPsmall : Tendsto (fun n ↦ Real.log (P n)/Real.log (N n)) atTop (𝓝 0))
    (hJsmall : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)/Real.log (N n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (m n)/Real.log (N n)) atTop (𝓝 (1/(h:ℝ))) := by
  let L : ℕ→ℝ := fun n ↦ Real.log (N n)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hN
  have hlogL : Tendsto (fun n ↦ Real.log (L n)/L n) atTop (𝓝 0) := log_div_self_atTop.comp hL
  have hzero : (h:ℝ)≠0 := by exact_mod_cast (show h≠0 by omega)
  have H : Tendsto (fun n ↦ (1+(h:ℝ)*(Real.log (L n)/L n)+Real.log (P n)/L n-
      lowerJ h (N n) (m n) (P n)/L n)/(h:ℝ)) atTop (𝓝 (1/(h:ℝ))) := by
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).add (hlogL.const_mul (h:ℝ))).add hPsmall).sub hJsmall).div_const (h:ℝ)
  apply H.congr'
  filter_upwards [hN.eventually_gt_atTop 1,hm,hP] with n hn hmn hpn
  have hl : 0<L n := Real.log_pos hn
  rw [lowerJ_log_identity h hn hmn hpn]
  dsimp [L] at hl ⊢
  field_simp [hl.ne',hzero]
  ring

theorem m_div_L_atTop (h : ℕ) (hh : 2≤h)
    (N m : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hmLog : Tendsto (fun n ↦ Real.log (m n)/Real.log (N n)) atTop (𝓝 (1/(h:ℝ)))) :
    Tendsto (fun n ↦ m n/Real.log (N n)) atTop atTop := by
  let L : ℕ→ℝ := fun n ↦ Real.log (N n)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hN
  have hlogL : Tendsto (fun n ↦ Real.log (L n)/L n) atTop (𝓝 0) := log_div_self_atTop.comp hL
  have hpos : 0<1/(h:ℝ) := by positivity
  have H : Tendsto (fun n ↦ (Real.log (m n)/L n-Real.log (L n)/L n)*L n) atTop atTop :=
    (show Tendsto (fun n ↦ Real.log (m n)/L n-Real.log (L n)/L n) atTop (𝓝 (1/(h:ℝ))) by
      simpa using hmLog.sub hlogL).pos_mul_atTop hpos hL
  have H' : Tendsto (fun n ↦ Real.log (m n)-Real.log (L n)) atTop atTop := by
    apply H.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  apply (Real.tendsto_exp_atTop.comp H').congr'
  filter_upwards [hm,hL.eventually_gt_atTop 0] with n hmn hn
  dsimp only [Function.comp_apply]
  rw [Real.exp_sub,Real.exp_log hmn,Real.exp_log hn]

private theorem eventually_mul_atTop_real {f g : ℕ→ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ f n*g n) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ hf
  filter_upwards [hf.eventually_ge_atTop 0,hg.eventually_ge_atTop 1] with n hn hg
  exact le_mul_of_one_le_right hn hg

theorem lowerRawBudget_atTop {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1)
    (N m P : ℕ→ℝ) (hN : Tendsto N atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n) (hP : ∀ᶠ n in atTop,0<P n)
    (hPsmall : Tendsto (fun n ↦ Real.log (P n)/Real.log (N n)) atTop (𝓝 0))
    (hJ : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)) atTop atTop)
    (hJsmall : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)/Real.log (N n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ lowerRawBudget h ε (N n) (m n) (P n)) atTop atTop := by
  have hml := m_div_L_atTop h hh N m hN hm (log_m_div_L h hh N m P hN hm hP hPsmall hJsmall)
  have H := eventually_mul_atTop_real hml hJ
  apply (H.const_mul_atTop (lowerCoeff_pos hh he)).congr
  intro n
  unfold lowerRawBudget
  ring


/-- All actual asymptotic assumptions on the scalar count. -/
structure LowerCountingRange (h : ℕ) (N m P : ℕ→ℝ) : Prop where
  N_atTop : Tendsto N atTop atTop
  m_pos : ∀ᶠ n in atTop,0<m n
  P_pos : ∀ᶠ n in atTop,0<P n
  P_small : Tendsto (fun n ↦ Real.log (P n)/Real.log (N n)) atTop (𝓝 0)
  J_atTop : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)) atTop atTop
  J_small : Tendsto (fun n ↦ lowerJ h (N n) (m n) (P n)/Real.log (N n)) atTop (𝓝 0)

noncomputable def lowerLogExpression (h : ℕ) (N m P : ℝ) (q : ℕ) : ℝ :=
  Real.log ((q:ℝ)+1)+(q:ℝ)*Real.log (Real.exp 1*h*N/q)+m*Real.log ((q:ℝ)^h/(N*P))

/-- Literal logarithmic equality in (prob), including the natural budget floor.
The coefficient is exactly -ε; all other terms vanish under the stated range. -/
theorem lower_count_log_limit {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1)
    (N m P : ℕ→ℝ) (H : LowerCountingRange h N m P) :
    Tendsto (fun n ↦ lowerLogExpression h (N n) (m n) (P n)
      (lowerBudget h ε (N n) (m n) (P n))/(m n*lowerJ h (N n) (m n) (P n)))
      atTop (𝓝 (-ε)) := by
  let L (n : ℕ) := Real.log (N n)
  let J (n : ℕ) := lowerJ h (N n) (m n) (P n)
  let C := lowerCoeff h ε
  let X (n : ℕ) := lowerRawBudget h ε (N n) (m n) (P n)
  let Q (n : ℕ) : ℝ := (lowerBudget h ε (N n) (m n) (P n):ℝ)
  have hC : 0<C := lowerCoeff_pos hh he
  have hhR : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp H.N_atTop
  have hJ : Tendsto J atTop atTop := H.J_atTop
  have hX : Tendsto X atTop atTop :=
    lowerRawBudget_atTop hh he N m P H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small
  have hQ : Tendsto Q atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α:=ℝ)).comp hX)
  have hfloor : Tendsto (fun n ↦ Q n/X n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hX
  have hlogFloor : Tendsto (fun n ↦ Real.log (Q n/X n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp hfloor)
  have hmlog := log_m_div_L h hh N m P H.N_atTop H.m_pos H.P_pos H.P_small H.J_small
  have hmdiv := m_div_L_atTop h hh N m H.N_atTop H.m_pos hmlog
  have hmatTop : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hmdiv
    filter_upwards [H.m_pos,hL.eventually_ge_atTop 1] with n hm hn
    exact div_le_self hm.le hn
  have hmJ : Tendsto (fun n ↦ m n*J n) atTop atTop := eventually_mul_atTop_real hmatTop hJ
  have hqRel : Tendsto (fun n ↦ Q n/(m n*J n/L n)) atTop (𝓝 C) := by
    apply (by simpa using hfloor.const_mul C : Tendsto (fun n ↦ C*(Q n/X n)) atTop (𝓝 C)).congr'
    filter_upwards [H.m_pos,hJ.eventually_gt_atTop 0,hL.eventually_gt_atTop 0] with n hm hj hl
    have hx : X n=C*m n*J n/L n := rfl
    rw [hx]
    field_simp [hm.ne',hj.ne',hl.ne',hC.ne']
  have hlogJ_L : Tendsto (fun n ↦ Real.log (J n)/L n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H.J_small
    · filter_upwards [hJ.eventually_ge_atTop 1,hL.eventually_gt_atTop 0] with n hj hl
      exact div_nonneg (Real.log_nonneg hj) hl.le
    · filter_upwards [hJ.eventually_ge_atTop 1,hL.eventually_gt_atTop 0] with n hj hl
      exact div_le_div_of_nonneg_right (Real.log_le_self (zero_le_one.trans hj)) hl.le
  have hlogL_L : Tendsto (fun n ↦ Real.log (L n)/L n) atTop (𝓝 0) := log_div_self_atTop.comp hL
  have hlogJ_J : Tendsto (fun n ↦ Real.log (J n)/J n) atTop (𝓝 0) := log_div_self_atTop.comp hJ
  have hlogQidentity : ∀ᶠ n in atTop, Real.log (Q n) =
      Real.log (Q n/X n)+Real.log C+Real.log (m n)+Real.log (J n)-Real.log (L n) := by
    filter_upwards [H.m_pos,hJ.eventually_gt_atTop 0,hL.eventually_gt_atTop 0,hQ.eventually_gt_atTop 0,hX.eventually_gt_atTop 0] with n hm hj hl hq hx
    have h1 : Real.log (Q n)=Real.log (Q n/X n)+Real.log (X n) := by
      rw [Real.log_div hq.ne' hx.ne'];ring
    rw [h1]
    have heq : X n=C*m n*J n/L n := rfl
    rw [heq,Real.log_div (by positivity) hl.ne',Real.log_mul (by positivity) hj.ne',
      Real.log_mul hC.ne' hm.ne']
    ring
  have hlogQL : Tendsto (fun n ↦ Real.log (Q n)/L n) atTop (𝓝 (1/(h:ℝ))) := by
    have h₁ := hlogFloor.div_atTop hL
    have h₂ : Tendsto (fun n ↦ Real.log C/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    have h₃ : Tendsto (fun n ↦ Real.log (m n)/L n) atTop (𝓝 (1/(h:ℝ))) := hmlog
    have h₄ := (((h₁.add h₂).add h₃).add hlogJ_L).sub hlogL_L
    apply (by simpa using h₄ : Tendsto (fun n ↦ Real.log (Q n/X n)/L n+Real.log C/L n+
      Real.log (m n)/L n+Real.log (J n)/L n-Real.log (L n)/L n) atTop (𝓝 (1/(h:ℝ)))).congr'
    filter_upwards [hlogQidentity] with n hn
    rw [hn]
    ring
  have hlist : Tendsto (fun n ↦ Real.log (Real.exp 1*h*N n/Q n)/L n) atTop
      (𝓝 (1-1/(h:ℝ))) := by
    have hconst : Tendsto (fun n ↦ (1+Real.log (h:ℝ))/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    have H' := (hconst.add (tendsto_const_nhds (x:=(1:ℝ)))).sub hlogQL
    apply (by simpa using H' : Tendsto (fun n ↦ (1+Real.log (h:ℝ))/L n+1-Real.log (Q n)/L n)
      atTop (𝓝 (1-1/(h:ℝ)))).congr'
    filter_upwards [H.N_atTop.eventually_gt_atTop 0,hL.eventually_gt_atTop 0,hQ.eventually_gt_atTop 0] with n hn hl hq
    rw [Real.log_div (by positivity) hq.ne',Real.log_mul (by positivity) hn.ne',
      Real.log_mul (Real.exp_pos 1).ne' hhR.ne',Real.log_exp]
    have heq : Real.log (N n)=L n := rfl
    rw [heq]
    field_simp [hl.ne']
  have hout : Tendsto (fun n ↦ Real.log ((Q n)^h/(N n*P n))/J n) atTop (𝓝 (-1)) := by
    have hcJ : Tendsto (fun n ↦ Real.log C/J n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hJ
    have hfJ := hlogFloor.div_atTop hJ
    have H' := (tendsto_const_nhds (x:=(-1:ℝ))).add (((hfJ.add hcJ).add hlogJ_J).const_mul (h:ℝ))
    apply (by simpa using H' : Tendsto (fun n ↦ -1+(h:ℝ)*(Real.log (Q n/X n)/J n+
        Real.log C/J n+Real.log (J n)/J n)) atTop (𝓝 (-1))).congr'
    filter_upwards [hlogQidentity,H.N_atTop.eventually_gt_atTop 1,H.m_pos,H.P_pos,
      hJ.eventually_gt_atTop 0,hQ.eventually_gt_atTop 0] with n hqlog hn hm hp hj hq
    rw [Real.log_div (pow_ne_zero _ hq.ne') (by positivity),Real.log_pow,
      Real.log_mul (by linarith : N n≠0) hp.ne',hqlog]
    have hid : J n=Real.log (N n)+(h:ℝ)*Real.log (L n)+Real.log (P n)-(h:ℝ)*Real.log (m n) :=
      lowerJ_log_identity h hn hm hp
    field_simp [hj.ne']
    rw [hid]
    ring
  have hqSmall : Tendsto (fun n ↦ Q n/(m n*J n)) atTop (𝓝 0) := by
    apply (hqRel.div_atTop hL).congr'
    filter_upwards [H.m_pos,hJ.eventually_gt_atTop 0,hL.eventually_gt_atTop 0] with n hm hj hl
    field_simp [hm.ne',hj.ne',hl.ne']
  have hlogSmall : Tendsto (fun n ↦ Real.log (Q n+1)/(m n*J n)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n ↦ (1:ℝ)/(m n*J n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hmJ
    have H' : Tendsto (fun n ↦ (Q n+1)/(m n*J n)) atTop (𝓝 0) := by
      simpa only [add_div,add_zero] using hqSmall.add hconst
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
    · filter_upwards [H.m_pos,hJ.eventually_gt_atTop 0,hQ.eventually_ge_atTop 0] with n hm hj hq
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_pos hm hj).le
    · filter_upwards [H.m_pos,hJ.eventually_gt_atTop 0,hQ.eventually_ge_atTop 0] with n hm hj hq
      exact div_le_div_of_nonneg_right (Real.log_le_self (by linarith)) (mul_pos hm hj).le
  have H' := (hlogSmall.add (hqRel.mul hlist)).add hout
  have hCeq : 0+C*(1-1/(h:ℝ))+(-1)=-ε := by
    unfold C lowerCoeff
    rw [Nat.cast_sub (by omega : 1≤h)]
    have hd : (h:ℝ)-1≠0 := by
      have : (2:ℝ)≤h := by exact_mod_cast hh
      linarith
    field_simp [hhR.ne',hd]
    ring
  rw [hCeq] at H'
  apply H'.congr'
  filter_upwards [H.m_pos,hJ.eventually_gt_atTop 0,hL.eventually_gt_atTop 0] with n hm hj hl
  change _ = (Real.log (Q n+1)+Q n*Real.log (Real.exp 1*h*N n/Q n)+m n*Real.log ((Q n)^h/(N n*P n)))/(m n*J n)
  field_simp [hm.ne',hj.ne',hl.ne']



theorem lowerBudget_le_N_eventually {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1)
    (N m P : ℕ→ℝ) (H : LowerCountingRange h N m P) :
    ∀ᶠ n in atTop, (lowerBudget h ε (N n) (m n) (P n):ℝ)≤N n := by
  let L (n : ℕ) := Real.log (N n)
  let J (n : ℕ) := lowerJ h (N n) (m n) (P n)
  let C := lowerCoeff h ε
  let X (n : ℕ) := lowerRawBudget h ε (N n) (m n) (P n)
  let Q (n : ℕ) : ℝ := (lowerBudget h ε (N n) (m n) (P n):ℝ)
  have hC : 0<C := lowerCoeff_pos hh he
  have hX : Tendsto X atTop atTop := lowerRawBudget_atTop hh he N m P H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small
  have hfloor : Tendsto (fun n ↦ Q n/X n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hX
  have Hq : Tendsto (fun n ↦ Q n/m n) atTop (𝓝 0) := by
    have H' := (hfloor.mul (H.J_small.const_mul C))
    apply (by simpa using H' : Tendsto (fun n ↦ Q n/X n*(C*(J n/L n))) atTop (𝓝 0)).congr'
    filter_upwards [H.m_pos,H.J_atTop.eventually_gt_atTop 0,H.N_atTop.eventually_gt_atTop 1] with n hm hj hn
    have hl : 0<L n := Real.log_pos hn
    have heq : X n=C*m n*J n/L n := rfl
    rw [heq]
    have hj' : 0<J n := hj
    field_simp [hC.ne',hm.ne',hj'.ne',hl.ne']
  have Hm := log_m_div_L h hh N m P H.N_atTop H.m_pos H.P_pos H.P_small H.J_small
  have hhR : (2:ℝ)≤h := by exact_mod_cast hh
  have hlim : (1:ℝ)/(h:ℝ)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  filter_upwards [Hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    Hm.eventually (gt_mem_nhds hlim),H.m_pos,H.N_atTop.eventually_gt_atTop 1] with n hq hm hmp hn
  have hqm : Q n≤m n := (div_le_iff₀ hmp).mp (hq.le) |>.trans_eq (one_mul _)
  have hl : 0<L n := Real.log_pos hn
  have hmN : m n≤N n := by
    have hm' := (div_lt_iff₀ hl).mp hm
    exact ((Real.log_lt_log_iff hmp (by linarith : 0<N n)).mp (by simpa [L] using hm')).le
  exact hqm.trans hmN

theorem lower_count_bound_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (N m P : ℕ→ℝ) (H : LowerCountingRange h N m P) :
    Tendsto (fun n ↦ lowerBoundExpression h (N n) (m n) (P n)
      (lowerBudget h ε (N n) (m n) (P n))) atTop (𝓝 0) := by
  let L (n : ℕ) := Real.log (N n)
  let J (n : ℕ) := lowerJ h (N n) (m n) (P n)
  let X (n : ℕ) := lowerRawBudget h ε (N n) (m n) (P n)
  let Q (n : ℕ) := lowerBudget h ε (N n) (m n) (P n)
  let E (n : ℕ) := lowerLogExpression h (N n) (m n) (P n) (Q n)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp H.N_atTop
  have hX : Tendsto X atTop atTop :=
    lowerRawBudget_atTop hh he1 N m P H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small
  have hQ : Tendsto (fun n ↦ (Q n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α:=ℝ)).comp hX)
  have hmdiv := m_div_L_atTop h hh N m H.N_atTop H.m_pos
    (log_m_div_L h hh N m P H.N_atTop H.m_pos H.P_pos H.P_small H.J_small)
  have hmatTop : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hmdiv
    filter_upwards [H.m_pos,hL.eventually_ge_atTop 1] with n hm hn
    exact div_le_self hm.le hn
  have hmJ := eventually_mul_atTop_real hmatTop H.J_atTop
  have Hlog := lower_count_log_limit hh he1 N m P H
  have hE : Tendsto E atTop atBot := by
    apply ((show Tendsto (fun n ↦ E n/(m n*J n)) atTop (𝓝 (-ε)) from Hlog).neg_mul_atTop (neg_lt_zero.mpr he0) hmJ).congr'
    filter_upwards [H.m_pos,H.J_atTop.eventually_gt_atTop 0] with n hm hj
    have hj' : 0<J n := hj
    field_simp [hm.ne',hj'.ne']
    rfl
  apply (Real.tendsto_exp_atBot.comp hE).congr'
  filter_upwards [H.N_atTop.eventually_gt_atTop 0,H.P_pos,hQ.eventually_gt_atTop 0] with n hn hp hq
  have hhR : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hbase : 0<Real.exp 1*(h:ℝ)*N n/Q n := by positivity
  have hout : 0<((Q n:ℝ)^h/(N n*P n)) := by positivity
  change Real.exp (E n)=lowerBoundExpression h (N n) (m n) (P n) (Q n)
  unfold E lowerLogExpression lowerBoundExpression
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),Real.exp_natCast_mul,Real.exp_log hbase,
    mul_comm (m n), ← Real.rpow_def_of_pos hout]
  rfl



/-- The genuinely weighted finite-table probability tends to zero uniformly:
the table T may change arbitrarily with N. -/
theorem weighted_box_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ)
    (T : ∀ n,(Fin h→Fin (N n))→Fin (N n))
    (w : ℕ→Fin h→ℝ) (hw : ∀ᶠ n in atTop,∀ i,1≤w n i)
    (hm : ∀ᶠ n in atTop,m n≤N n)
    (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun n ↦ ∏ i,w n i)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n)) (m n)
      (fun S ↦ ∃ B : Box (fun _ : Fin h ↦ Fin (N n)),
        weightedCost (w n) B≤(lowerBudget h ε (N n) (m n) (∏ i,w n i):ℝ) ∧
        Covers (T n) B S)) atTop (𝓝 0) := by
  have Hbound := lower_count_bound_tendsto_zero hh he0 he1 _ _ _ H
  have hq := lowerBudget_le_N_eventually hh he1 _ _ _ H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hbound
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hm,hw,hq,H.N_atTop.eventually_gt_atTop 0] with n hmn hwn hqn hnp
    have hNp : 0<N n := by exact_mod_cast hnp
    let _ : Nonempty (Fin (N n)) := ⟨⟨0,hNp⟩⟩
    have hqNat : lowerBudget h ε (N n) (m n) (∏ i,w n i)≤N n := by exact_mod_cast hqn
    have hqn' : lowerBudget h ε (N n) (m n) (∏ i,w n i)≤h*N n :=
      hqNat.trans (Nat.le_mul_of_pos_left _ (by omega))
    simpa [lowerBoundExpression,Real.rpow_natCast] using
      weighted_box_probability_bound (T n) (N n) (Fintype.card_fin _) (fun _ ↦ Fintype.card_fin _)
        (w n) hwn (m n) (lowerBudget h ε (N n) (m n) (∏ i,w n i)) hmn hqn'

/-- Actual common-list probabilities, uniformly over all full finite tables. -/
theorem common_list_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ)
    (T : ∀ n,(Fin h→Fin (N n))→Fin (N n))
    (hm : ∀ᶠ n in atTop,m n≤N n)
    (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n)) (m n)
      (fun S ↦ ∃ B : Finset (Fin (N n)),B.card≤lowerBudget h ε (N n) (m n) 1 ∧
        Covers (T n) (commonBox B) S)) atTop (𝓝 0) := by
  have Hbound := lower_count_bound_tendsto_zero hh he0 he1 _ _ _ H
  have hq := lowerBudget_le_N_eventually hh he1 _ _ _ H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hbound
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hm,hq,H.N_atTop.eventually_gt_atTop 0] with n hmn hqn hnp
    have hNp : 0<N n := by exact_mod_cast hnp
    let _ : Nonempty (Fin (N n)) := ⟨⟨0,hNp⟩⟩
    have hqNat : lowerBudget h ε (N n) (m n) 1≤N n := by exact_mod_cast hqn
    simpa [lowerBoundExpression,Real.rpow_natCast] using
      common_list_probability_bound (T n) (by omega : 1≤h) (N n) (Fintype.card_fin _)
        (m n) (lowerBudget h ε (N n) (m n) 1) hmn hqNat

open scoped Pointwise in
theorem group_basis_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (G : ℕ→Type*) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] (m : ℕ→ℕ)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n ↦ (Fintype.card (G n):ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1)) :
    Tendsto (fun n ↦ uniformProbability (G n) (m n)
      (fun S ↦ ∃ B : Finset (G n),B.card≤lowerBudget h ε (Fintype.card (G n)) (m n) 1 ∧
         S⊆B^h)) atTop (𝓝 0) := by
  have Hbound := lower_count_bound_tendsto_zero hh he0 he1 _ _ _ H
  have hq := lowerBudget_le_N_eventually hh he1 _ _ _ H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hbound
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [hm,hq] with n hmn hqn
    have hqNat : lowerBudget h ε (Fintype.card (G n)) (m n) 1≤Fintype.card (G n) := by exact_mod_cast hqn
    simpa [lowerBoundExpression,Real.rpow_natCast] using
      group_basis_probability_bound (G:=G n) (by omega : 1≤h)
        (m n) (lowerBudget h ε (Fintype.card (G n)) (m n) 1) hmn hqNat



/-- Critical target size, the literal natural floor of N^(1/h). -/
noncomputable def criticalTargets (h : ℕ) (N : ℝ) : ℕ :=
  ⌊N^((1:ℝ)/h)⌋₊

theorem criticalTargets_range {h : ℕ} (hh : 2≤h) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    LowerCountingRange h N (fun n ↦ (criticalTargets h (N n):ℝ)) (fun _ ↦ 1) := by
  let L (n : ℕ) := Real.log (N n)
  let R (n : ℕ) := (N n)^((1:ℝ)/h)
  let M (n : ℕ) : ℝ := (criticalTargets h (N n):ℝ)
  let J (n : ℕ) := lowerJ h (N n) (M n) 1
  have hhR : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hp : 0<(1:ℝ)/(h:ℝ) := by positivity
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hN
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop hp).comp hN
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α:=ℝ)).comp hR)
  have hf : Tendsto (fun n ↦ M n/R n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hR
  have hlogf : Tendsto (fun n ↦ Real.log (M n/R n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hf)
  have hJid : ∀ᶠ n in atTop, J n=(h:ℝ)*Real.log (L n)-(h:ℝ)*Real.log (M n/R n) := by
    filter_upwards [hN.eventually_gt_atTop 1,hM.eventually_gt_atTop 0,hR.eventually_gt_atTop 0] with n hn hm hr
    unfold J
    rw [lowerJ_log_identity h hn hm one_pos, Real.log_one,add_zero,Real.log_div hm.ne' hr.ne']
    have hlogR : Real.log (R n)=Real.log (N n)*((1:ℝ)/h) := by
      unfold R; rw [Real.log_rpow (by linarith)]; ring
    rw [hlogR]
    dsimp [L]
    field_simp [hhR.ne']
    ring
  have hJ : Tendsto J atTop atTop := by
    have hlogL : Tendsto (fun n ↦ Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
    have H' := (hlogL.const_mul_atTop hhR)
    have hsmall : Tendsto (fun n ↦ (h:ℝ)*Real.log (M n/R n)) atTop (𝓝 0) := by simpa using hlogf.const_mul (h:ℝ)
    apply tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1) H')
    filter_upwards [hJid,hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hi hs
    rw [hi]
    linarith
  have hsmall : Tendsto (fun n ↦ J n/L n) atTop (𝓝 0) := by
    have hl := (log_div_self_atTop.comp hL).const_mul (h:ℝ)
    have hf' := (hlogf.div_atTop hL).const_mul (h:ℝ)
    apply (by simpa using hl.sub hf' : Tendsto (fun n ↦ (h:ℝ)*(Real.log (L n)/L n)-
      (h:ℝ)*(Real.log (M n/R n)/L n)) atTop (𝓝 0)).congr'
    filter_upwards [hJid] with n hn
    rw [hn]
    ring
  exact ⟨hN,hM.eventually_gt_atTop 0,Eventually.of_forall (fun _ ↦ one_pos),
    by simp [Real.log_one],hJ,hsmall⟩

theorem criticalTargets_eventually_le {h : ℕ} (hh : 2≤h) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop,(criticalTargets h (N n):ℝ)≤N n := by
  have hhR : (2:ℝ)≤h := by exact_mod_cast hh
  have hp : (1:ℝ)/(h:ℝ)≤1 := (div_le_one (by linarith)).mpr (by linarith)
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  have hr : 0≤(N n)^((1:ℝ)/h) := Real.rpow_nonneg (by linarith) _
  exact (Nat.floor_le hr).trans (Real.rpow_le_self_of_one_le hn hp)

theorem critical_lower_budget_constant {h : ℕ} (hh : 2≤h) {ε : ℝ} (he : ε<1)
    (N : ℕ→ℝ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (lowerBudget h ε (N n) (criticalTargets h (N n)) 1:ℝ)/
        ((N n)^((1:ℝ)/h)*Real.log (Real.log (N n))/Real.log (N n)))
      atTop (𝓝 ((1-ε)*(h:ℝ)^2/(h-1:ℕ))) := by
  let L (n : ℕ) := Real.log (N n)
  let R (n : ℕ) := (N n)^((1:ℝ)/h)
  let M (n : ℕ) : ℝ := (criticalTargets h (N n):ℝ)
  let J (n : ℕ) := lowerJ h (N n) (M n) 1
  let C := lowerCoeff h ε
  let X (n : ℕ) := lowerRawBudget h ε (N n) (M n) 1
  let Q (n : ℕ) : ℝ := (lowerBudget h ε (N n) (M n) 1:ℝ)
  have hC : 0<C := lowerCoeff_pos hh he
  have hhR : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hp : 0<(1:ℝ)/(h:ℝ) := by positivity
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hN
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop hp).comp hN
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α:=ℝ)).comp hR)
  have hf : Tendsto (fun n ↦ M n/R n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hR
  have hlogf : Tendsto (fun n ↦ Real.log (M n/R n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hf)
  have hJid : ∀ᶠ n in atTop, J n=(h:ℝ)*Real.log (L n)-(h:ℝ)*Real.log (M n/R n) := by
    filter_upwards [hN.eventually_gt_atTop 1,hM.eventually_gt_atTop 0,hR.eventually_gt_atTop 0] with n hn hm hr
    unfold J
    rw [lowerJ_log_identity h hn hm one_pos, Real.log_one,add_zero,Real.log_div hm.ne' hr.ne']
    have hlogR : Real.log (R n)=Real.log (N n)*((1:ℝ)/h) := by
      unfold R; rw [Real.log_rpow (by linarith)]; ring
    rw [hlogR]
    dsimp [L]
    field_simp [hhR.ne']
    ring
  have hlogL : Tendsto (fun n ↦ Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
  have hJratio : Tendsto (fun n ↦ J n/Real.log (L n)) atTop (𝓝 (h:ℝ)) := by
    have hsmall := (hlogf.div_atTop hlogL).const_mul (h:ℝ)
    have H' := (tendsto_const_nhds (x:=(h:ℝ))).sub hsmall
    apply (by simpa using H' : Tendsto (fun n ↦ (h:ℝ)-(h:ℝ)*(Real.log (M n/R n)/Real.log (L n))) atTop (𝓝 (h:ℝ))).congr'
    filter_upwards [hJid,hlogL.eventually_gt_atTop 0] with n hn hl
    rw [hn]
    field_simp [hl.ne']
  have H := criticalTargets_range hh N hN
  have hX : Tendsto X atTop atTop :=
    lowerRawBudget_atTop hh he N M (fun _ ↦ 1) H.N_atTop H.m_pos H.P_pos H.P_small H.J_atTop H.J_small
  have hq : Tendsto (fun n ↦ Q n/X n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hX
  have H' := hq.mul ((hf.const_mul C).mul hJratio)
  have heq : 1*(C*1*(h:ℝ))=(1-ε)*(h:ℝ)^2/(h-1:ℕ) := by unfold C lowerCoeff; ring
  rw [heq] at H'
  apply H'.congr'
  filter_upwards [H.m_pos,H.J_atTop.eventually_gt_atTop 0,hR.eventually_gt_atTop 0,
    hL.eventually_gt_atTop 0,hlogL.eventually_gt_atTop 0] with n hm hj hr hl hll
  change Q n/X n*(C*(M n/R n)*(J n/Real.log (L n)))=Q n/(R n*Real.log (L n)/L n)
  have hx : X n=C*M n*J n/L n := rfl
  have hj' : 0<J n := hj
  have hm' : 0<M n := hm
  rw [hx]
  field_simp [hC.ne',hm'.ne',hj'.ne',hr.ne',hl.ne',hll.ne']

open scoped Pointwise in
theorem group_critical_probability_tendsto_zero {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (G : ℕ→Type*) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n ↦ (Fintype.card (G n):ℝ)) atTop atTop) :
    Tendsto (fun n ↦ uniformProbability (G n) (criticalTargets h (Fintype.card (G n)))
      (fun S ↦ ∃ B : Finset (G n),B.card≤lowerBudget h ε (Fintype.card (G n))
         (criticalTargets h (Fintype.card (G n))) 1 ∧ S⊆B^h)) atTop (𝓝 0) := by
  have H := criticalTargets_range hh (fun n ↦ (Fintype.card (G n):ℝ)) hN
  have hm := criticalTargets_eventually_le hh (fun n ↦ (Fintype.card (G n):ℝ)) hN
  apply group_basis_probability_tendsto_zero hh he0 he1 G (fun n ↦ criticalTargets h (Fintype.card (G n))) _ H
  filter_upwards [hm] with n hn
  exact_mod_cast hn



/-- An actual uniform probability below one has a genuine counterevent
among the m-subsets. -/
theorem exists_target_not_event {A : Type*} [Fintype A] {m : ℕ}
    (hm : m≤Fintype.card A) (E : Finset A→Prop)
    (h : uniformProbability A m E<1) :
    ∃ S : Finset A,S.card=m ∧ ¬ E S := by
  classical
  by_contra! H
  have he : @Finset.filter (Finset A) E (fun _ ↦ Classical.propDecidable _) (mSubsets A m)=mSubsets A m :=
    Finset.filter_true_of_mem (fun S hS ↦ H S (mem_mSubsets.mp hS))
  have hpos : 0<((mSubsets A m).card:ℝ) := by rw [card_mSubsets];exact_mod_cast Nat.choose_pos hm
  rw [uniformProbability,he,div_self hpos.ne'] at h
  exact (lt_irrefl _ h)

open scoped Pointwise in
theorem group_critical_exists_hard {h : ℕ} (hh : 2≤h) {ε : ℝ}
    (he0 : 0<ε) (he1 : ε<1) (G : ℕ→Type*) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n ↦ (Fintype.card (G n):ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∃ S : Finset (G n),S.card=criticalTargets h (Fintype.card (G n)) ∧
      ∀ B : Finset (G n), S⊆B^h →
        lowerBudget h ε (Fintype.card (G n)) (criticalTargets h (Fintype.card (G n))) 1<B.card := by
  have hp := group_critical_probability_tendsto_zero hh he0 he1 G hN
  have hm := criticalTargets_eventually_le hh (fun n ↦ (Fintype.card (G n):ℝ)) hN
  filter_upwards [hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hm] with n hn hmn
  obtain ⟨S,hS,hbad⟩ := exists_target_not_event (by exact_mod_cast hmn) _ hn
  refine ⟨S,hS,fun B hB ↦ ?_⟩
  by_contra! hc
  exact hbad ⟨B,hc,hB⟩

/-- The source constant 4 in the two-factor case. -/
theorem critical_two_lower_constant {ε : ℝ} (he : ε<1) (N : ℕ→ℝ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (lowerBudget 2 ε (N n) (criticalTargets 2 (N n)) 1:ℝ)/
        ((N n)^((1:ℝ)/2)*Real.log (Real.log (N n))/Real.log (N n)))
      atTop (𝓝 (4*(1-ε))) := by
  convert critical_lower_budget_constant (h:=2) (by decide) he N hN using 1
  norm_num
  ring


end SharpSparseBases
