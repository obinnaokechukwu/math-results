module
public import Erdos1189.SmoothCutoffMassError
public import Erdos1189.CutoffScaledCost
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- The quadratic Taylor error, obtained from the exact stock logarithm
series estimate at one term. -/
theorem log_one_add_quadratic_error {t:ℝ} (h:|t|≤1/2) : |Real.log (1+t)-t|≤2*t^2 := by
  have h' : |-t|<1 := by rw [abs_neg];linarith
  have he := Real.abs_log_sub_add_sum_range_le h' 1
  norm_num [Finset.sum_range_one,abs_neg] at he
  have he' : |Real.log (1+t)-t|≤|t|^2/(1-|t|) := by
    rw [sq_abs]
    convert he using 1; ring
  have hh : 0<1-|t| := by linarith
  refine he'.trans ((div_le_iff₀ hh).mpr ?_)
  rw [sq_abs]
  nlinarith [mul_nonneg (sq_nonneg t) (show 0≤1-2*|t| by linarith)]

/-- The elementary logarithmic square is eventually dominated by L. -/
theorem log_shift_sq_le_eventually (C:ℝ) : ∀ᶠ L:ℝ in atTop,16≤L∧(C+Real.log L/2)^2≤L := by
  have hC : Tendsto (fun L:ℝ=>2*C^2/L) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have hLog : Tendsto (fun L:ℝ=>(Real.log L)^2/L/2) atTop (𝓝 0):=by
    simpa only [zero_div] using log_sq_div_atTop.div_const 2
  have hh : Tendsto (fun L:ℝ=>2*C^2/L+(Real.log L)^2/L/2) atTop (𝓝 0):=by
    simpa only [zero_add] using hC.add hLog
  have hsmall := hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (16:ℝ),hsmall] with L hL hs
  refine ⟨hL,?_⟩
  have hL0 : 0<L:=by linarith
  have hNum : 2*C^2+(Real.log L)^2/2≤L:=by
    have h1 : (2*C^2+(Real.log L)^2/2)/L≤1 := by
      have he : (2*C^2+(Real.log L)^2/2)/L=2*C^2/L+(Real.log L)^2/L/2 := by ring
      rw [he]
      exact hs.le
    simpa only [one_mul] using (div_le_iff₀ hL0).mp h1
  nlinarith [sq_nonneg (C-Real.log L/2)]

/-- Uniform bounded remainder for the smooth-mass expression at any real
cutoff Z within fixed positive factors of √(k log k). -/
theorem smooth_scaled_expression_error (a b : ℝ) (ha:0<a) (hb:0<b) :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,∀ Z:ℝ,a*reciprocalScale (k:ℝ)≤Z→Z≤b*reciprocalScale (k:ℝ)→
      |(2*Real.log (k:ℝ)-Real.log Z-Real.log (k:ℝ)*Real.log (Real.log (k:ℝ)/Real.log Z))-
       ((3/2-Real.log 2)*Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/2)|≤C := by
  let K:=|Real.log a|+|Real.log b|
  have hK:0≤K:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨K+8,by linarith,?_⟩
  have hTop : Tendsto (fun k:ℕ=>Real.log (k:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (3:ℕ),hTop (log_shift_sq_le_eventually K)] with k hk hLarge
  intro Z hlo hhi
  let L:=Real.log (k:ℝ)
  let v:=Real.log Z-L/2
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hL0:0<L:=Real.log_pos (by exact_mod_cast (show 1<k by omega))
  have hL16:16≤L:=hLarge.1
  have hLogL:0≤Real.log L:=Real.log_nonneg (by linarith)
  have hY0:0<reciprocalScale (k:ℝ):=Real.sqrt_pos.mpr (mul_pos hk0 hL0)
  have hZ0:0<Z:=(mul_pos ha hY0).trans_le hlo
  have hYlog:Real.log (reciprocalScale (k:ℝ))=(L+Real.log L)/2:=by
    unfold reciprocalScale
    rw [Real.log_sqrt (mul_nonneg hk0.le hL0.le),Real.log_mul hk0.ne' hL0.ne']
  have hloa:=Real.log_le_log (mul_pos ha hY0) hlo
  have hhib:=Real.log_le_log hZ0 hhi
  rw [Real.log_mul ha.ne' hY0.ne',hYlog] at hloa
  rw [Real.log_mul hb.ne' hY0.ne',hYlog] at hhib
  have hv : |v-Real.log L/2|≤K := by
    rw [abs_le]
    unfold K v
    constructor <;> linarith [le_abs_self (Real.log a),le_abs_self (Real.log b),neg_abs_le (Real.log a),neg_abs_le (Real.log b)]
  have hvabs: |v|≤K+Real.log L/2 := by
    calc
      |v|=|(v-Real.log L/2)+Real.log L/2|:=by ring_nf
      _≤|v-Real.log L/2|+|Real.log L/2|:=abs_add_le _ _
      _≤_:=by rw [abs_of_nonneg (by linarith : 0≤Real.log L/2)];linarith
  have hv2 : v^2≤L := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hvabs 2).trans hLarge.2
  have hsmall : |2*v/L|≤1/2 := by
    rw [abs_div,abs_of_pos hL0,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    apply (div_le_iff₀ hL0).mpr
    have hAbsSq : |v|^2≤L:=by rwa [sq_abs]
    nlinarith [sq_nonneg (|v|-4)]
  have hTaylor:=log_one_add_quadratic_error hsmall
  have hPos:0<1+2*v/L:=by have h:= (abs_le.mp hsmall).1;linarith
  have hBpos : 0<Real.log Z := by
    have hh : 0<(L/2)*(1+2*v/L):=mul_pos (by linarith) hPos
    have hEq : (L/2)*(1+2*v/L)=Real.log Z:=by unfold v;field_simp [hL0.ne'];ring
    rwa [hEq] at hh
  have hLog : Real.log (L/Real.log Z)=Real.log 2-Real.log (1+2*v/L) := by
    have he : L/Real.log Z=2/(1+2*v/L) := by
      unfold v
      field_simp [hL0.ne',hBpos.ne',hPos.ne']
      ring
    rw [he,Real.log_div (by norm_num) hPos.ne']
  have hErr : |L*(Real.log (1+2*v/L)-2*v/L)|≤8 := by
    rw [abs_mul,abs_of_pos hL0]
    calc
      _≤L*(2*(2*v/L)^2):=mul_le_mul_of_nonneg_left hTaylor hL0.le
      _=8*(v^2/L):=by field_simp [hL0.ne'];ring
      _≤8:=by have h: v^2/L≤1:=(div_le_iff₀ hL0).mpr (by simpa only [one_mul] using hv2);linarith
  change |(2*L-Real.log Z-L*Real.log (L/Real.log Z))-((3/2-Real.log 2)*L+Real.log L/2)|≤K+8
  rw [hLog,show 2*L-Real.log Z-L*(Real.log 2-Real.log (1+2*v/L))-
      ((3/2-Real.log 2)*L+Real.log L/2)=(v-Real.log L/2)+L*(Real.log (1+2*v/L)-2*v/L) by
    unfold v;field_simp [hL0.ne'];ring]
  exact (abs_add_le _ _).trans (add_le_add hv hErr)

end Erdos1189
