module
public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section
namespace TuranConvex
open MeasureTheory
private theorem panelHeight_deriv (a b x : ℝ) :
    HasDerivAt (panelHeight a b) (panelSlope b x) x := by
  unfold panelHeight panelSlope
  convert (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).sub
    (hasDerivAt_pow 2 x)) using 1 <;> simp [Pi.sub_def, Pi.add_def]
private theorem panelSlope_deriv (b x : ℝ) :
    HasDerivAt (fun y ↦ (panelSlope b y : ℂ)) (-2) x := by
  have h : HasDerivAt (panelSlope b) (-2) x := by
    unfold panelSlope
    simpa [Pi.sub_def] using (hasDerivAt_const x b).sub ((hasDerivAt_id x).const_mul 2)
  simpa using h.ofReal_comp
private theorem panelPhase_deriv (s x : ℝ) :
    HasDerivAt (panelPhase s) (panelPhase s x * (-Complex.I * (s : ℂ))) x := by
  have h := ((Complex.hasDerivAt_exp ((-Complex.I * (s : ℂ)) * (x : ℂ))).comp
    (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul (-Complex.I * (s : ℂ)))).comp_ofReal
  unfold panelPhase
  simpa [Function.comp_def] using h
private theorem panelB0_deriv (b s x : ℝ) (hp : panelSlope b x ≠ 0) :
    HasDerivAt (panelB0 b s) (panelB1 b s x * (panelSlope b x : ℂ)) x := by
  have hz : (panelSlope b x : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold panelB0
  convert (panelPhase_deriv s x).div (panelSlope_deriv b x) hz using 1
  unfold panelB1
  field_simp
  ring
private theorem panelB1_deriv (b s x : ℝ) (hp : panelSlope b x ≠ 0) :
    HasDerivAt (panelB1 b s) (panelB2 b s x) x := by
  have hz : (panelSlope b x : ℂ) ≠ 0 := by exact_mod_cast hp
  have hh := panelSlope_deriv b x
  have h2 := (hasDerivAt_const x (-Complex.I * (s : ℂ))).div (hh.pow 2) (pow_ne_zero 2 hz)
  have h3 := (hasDerivAt_const x (2 : ℂ)).div (hh.pow 3) (pow_ne_zero 3 hz)
  unfold panelB1
  convert (panelPhase_deriv s x).mul (h2.add h3) using 1
  unfold panelB2
  simp only [Pi.div_apply, Pi.pow_apply, Pi.add_apply]
  field_simp
  ring
private theorem panelSin_deriv (a b t x : ℝ) :
    HasDerivAt (fun y ↦ (Real.sin (t * panelHeight a b y) : ℂ))
      ((Real.cos (t * panelHeight a b x) : ℂ) * ((t : ℂ) * (panelSlope b x : ℂ))) x := by
  simpa using ((Real.hasDerivAt_sin _).comp x ((panelHeight_deriv a b x).const_mul t)).ofReal_comp
private theorem panelCos_deriv (a b t x : ℝ) :
    HasDerivAt (fun y ↦ (Real.cos (t * panelHeight a b y) : ℂ))
      (-(Real.sin (t * panelHeight a b x) : ℂ) * ((t : ℂ) * (panelSlope b x : ℂ))) x := by
  simpa using ((Real.hasDerivAt_cos _).comp x ((panelHeight_deriv a b x).const_mul t)).ofReal_comp
end TuranConvex
namespace TuranConvex
/-- Exact twice-integrated identity, with both endpoint terms retained. -/
theorem quadraticPanel_ibp (a b s t l r : ℝ) (ht : 0 < t) (hlr : l ≤ r)
    (hp : ∀ x ∈ Set.Icc l r, 1 ≤ |panelSlope b x|) :
    2*(t : ℂ)*(∫ x in l..r, panelPhase s x * (Real.sin (t * panelHeight a b x) : ℂ)) =
      -2*(panelB0 b s r * (Real.cos (t * panelHeight a b r) : ℂ) -
          panelB0 b s l * (Real.cos (t * panelHeight a b l) : ℂ)) +
      (2/(t : ℂ)) * (panelB1 b s r * (Real.sin (t * panelHeight a b r) : ℂ) -
        panelB1 b s l * (Real.sin (t * panelHeight a b l) : ℂ) -
        ∫ x in l..r, panelB2 b s x * (Real.sin (t * panelHeight a b x) : ℂ))  := by
  let P := fun x ↦ (panelSlope b x : ℂ)
  let S := fun x ↦ (Real.sin (t * panelHeight a b x) : ℂ)
  let C := fun x ↦ (Real.cos (t * panelHeight a b x) : ℂ)
  let Q := Set.uIcc l r
  have hp' : ∀ x ∈ Q, panelSlope b x ≠ 0 := by
    intro x hx hx0
    have hx1 := hp x (by simpa [Q, Set.uIcc_of_le hlr] using hx)
    norm_num [hx0] at hx1
  have hz : ∀ x ∈ Q, P x ≠ 0 := fun x hx ↦ by
    dsimp [P]
    exact_mod_cast hp' x hx
  have hPc : ContinuousOn P Q := fun x _ ↦ (panelSlope_deriv b x).continuousAt.continuousWithinAt
  have hSc : ContinuousOn S Q := fun x _ ↦ (panelSin_deriv a b t x).continuousAt.continuousWithinAt
  have hCc : ContinuousOn C Q := fun x _ ↦ (panelCos_deriv a b t x).continuousAt.continuousWithinAt
  have h1c : ContinuousOn (panelB1 b s) Q := fun x hx ↦
    (panelB1_deriv b s x (hp' x hx)).continuousAt.continuousWithinAt
  have h2c : ContinuousOn (panelB2 b s) Q := by
    unfold panelB2
    have eph : ContinuousOn (panelPhase s) Q := fun x _ ↦ (panelPhase_deriv s x).continuousAt.continuousWithinAt
    exact eph.mul
      (((continuousOn_const.div (hPc.pow 2) (fun x hx ↦ pow_ne_zero _ (hz x hx))).add
        (continuousOn_const.div (hPc.pow 3) (fun x hx ↦ pow_ne_zero _ (hz x hx)))).add
        (continuousOn_const.div (hPc.pow 4) (fun x hx ↦ pow_ne_zero _ (hz x hx))))
  have h0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := panelB0 b s) (v := C) (u' := fun x ↦ panelB1 b s x * P x)
    (v' := fun x ↦ -S x * ((t : ℂ) * P x)) (a := l) (b := r)
    (fun x hx ↦ (panelB0_deriv b s x (hp' x hx)).hasDerivWithinAt)
    (fun x _ ↦ (panelCos_deriv a b t x).hasDerivWithinAt)
    ((h1c.mul hPc).intervalIntegrable) ((hSc.neg.mul (continuousOn_const.mul hPc)).intervalIntegrable)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := panelB1 b s) (v := S) (u' := panelB2 b s)
    (v' := fun x ↦ C x * ((t : ℂ) * P x)) (a := l) (b := r)
    (fun x hx ↦ (panelB1_deriv b s x (hp' x hx)).hasDerivWithinAt)
    (fun x _ ↦ (panelSin_deriv a b t x).hasDerivWithinAt)
    h2c.intervalIntegrable ((hCc.mul (continuousOn_const.mul hPc)).intervalIntegrable)
  have e0 : (-(t : ℂ))*(∫ x in l..r, panelPhase s x*S x) =
      panelB0 b s r*C r-panelB0 b s l*C l-∫ x in l..r, panelB1 b s x*P x*C x := by
    rw [← h0, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    unfold panelB0
    change -(t : ℂ)*(panelPhase s x*S x) =
      panelPhase s x / P x * (-S x*((t : ℂ)*P x))
    field_simp [hz x hx]
  have e1 : (t : ℂ)*(∫ x in l..r, panelB1 b s x*P x*C x) =
      panelB1 b s r*S r-panelB1 b s l*S l-∫ x in l..r, panelB2 b s x*S x := by
    rw [← h1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  change 2*(t : ℂ)*(∫ x in l..r, panelPhase s x*S x) =
    -2*(panelB0 b s r*C r-panelB0 b s l*C l) +
    (2/(t : ℂ))*(panelB1 b s r*S r-panelB1 b s l*S l-∫ x in l..r, panelB2 b s x*S x)
  field_simp [ht']
  linear_combination -(t : ℂ)*e0 + e1


end TuranConvex
namespace TuranConvex
private theorem panelPhase_norm (s x : ℝ) : ‖panelPhase s x‖ = 1 := by
  simp [panelPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
private theorem panelSlope_div_norm (b x : ℝ) (z : ℂ) (n : ℕ)
    (hp : 1 ≤ |panelSlope b x|) :
    ‖z / (panelSlope b x : ℂ)^n‖ ≤ ‖z‖ := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ hp)
private theorem panelB1_norm (b s x : ℝ) (hp : 1 ≤ |panelSlope b x|) :
    ‖panelB1 b s x‖ ≤ |s|+2 := by
  unfold panelB1
  rw [norm_mul, panelPhase_norm, one_mul]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ‖-Complex.I*(s : ℂ)‖ + ‖(2 : ℂ)‖ :=
      add_le_add (panelSlope_div_norm _ _ _ _ hp) (panelSlope_div_norm _ _ _ _ hp)
    _ = _ := by simp [Real.norm_eq_abs]
private theorem panelB2_norm (b s x : ℝ) (hp : 1 ≤ |panelSlope b x|) :
    ‖panelB2 b s x‖ ≤ s^2+6*|s|+12 := by
  unfold panelB2
  rw [norm_mul, panelPhase_norm, one_mul]
  let A := (-Complex.I*(s : ℂ))^2 / (panelSlope b x : ℂ)^2
  let B := (6 : ℂ)*(-Complex.I*(s : ℂ)) / (panelSlope b x : ℂ)^3
  let C := 12 / (panelSlope b x : ℂ)^4
  calc
    ‖A+B+C‖ ≤ ‖A+B‖ + ‖C‖ := norm_add_le _ _
    _ ≤ (‖A‖ + ‖B‖) + ‖C‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ (‖(-Complex.I*(s : ℂ))^2‖ + ‖(6 : ℂ)*(-Complex.I*(s : ℂ))‖) + ‖(12 : ℂ)‖ :=
      add_le_add (add_le_add (panelSlope_div_norm _ _ _ _ hp) (panelSlope_div_norm _ _ _ _ hp))
        (panelSlope_div_norm _ _ _ _ hp)
    _ = _ := by norm_num [norm_mul,norm_pow,Real.norm_eq_abs,sq_abs]
private theorem norm_panel_mul_sin_le (z : ℂ) (v : ℝ) : ‖z*(Real.sin v : ℂ)‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
end TuranConvex
namespace TuranConvex
/-- Uniform norm bound for the error after the first endpoint contribution. -/
theorem quadraticPanel_error_le (a b s t l r : ℝ) (ht : 0 < t) (hlr : l ≤ r)
    (hp : ∀ x ∈ Set.Icc l r, 1 ≤ |panelSlope b x|) :
    ‖2*(t : ℂ)*(∫ x in l..r, panelPhase s x * (Real.sin (t * panelHeight a b x) : ℂ)) +
      2*(panelB0 b s r * (Real.cos (t * panelHeight a b r) : ℂ) -
          panelB0 b s l * (Real.cos (t * panelHeight a b l) : ℂ))‖ ≤
      (2/t) * (2*(|s|+2) + (r-l)*(s^2+6*|s|+12))  := by
  let S := fun x ↦ (Real.sin (t * panelHeight a b x) : ℂ)
  let G := fun x ↦ panelB1 b s x*S x
  let F := fun x ↦ panelB2 b s x*S x
  let B := panelB0 b s r*(Real.cos (t*panelHeight a b r) : ℂ) -
    panelB0 b s l*(Real.cos (t*panelHeight a b l) : ℂ)
  have he := quadraticPanel_ibp a b s t l r ht hlr hp
  change 2*(t : ℂ)*(∫ x in l..r, panelPhase s x*S x) =
    -2*B + (2/(t : ℂ))*(G r -G l - ∫ x in l..r, F x) at he
  have he' : 2*(t : ℂ)*(∫ x in l..r, panelPhase s x*S x) + 2*B =
      (2/(t : ℂ))*(G r -G l - ∫ x in l..r, F x) := by linear_combination he
  have hG : ∀ x ∈ Set.Icc l r, ‖G x‖ ≤ |s|+2 := fun x hx ↦
    (norm_panel_mul_sin_le _ _).trans (panelB1_norm b s x (hp x hx))
  have hF : ‖∫ x in l..r, F x‖ ≤ (s^2+6*|s|+12)*(r-l) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hlr)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hxr : x ∈ Set.Icc l r := by
      rw [Set.uIoc_of_le hlr] at hx
      exact ⟨hx.1.le,hx.2⟩
    exact (norm_panel_mul_sin_le _ _).trans (panelB2_norm b s x (hp x hxr))
  change ‖2*(t : ℂ)*(∫ x in l..r, panelPhase s x*S x) + 2*B‖ ≤ _
  rw [he', norm_mul]
  have hscale : ‖2/(t : ℂ)‖ = 2/t := by simp [Real.norm_eq_abs,abs_of_pos ht]
  rw [hscale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := hG r ⟨hlr,le_rfl⟩
  have hl := hG l ⟨le_rfl,hlr⟩
  calc
    _ ≤ ‖G r-G l‖ + ‖∫ x in l..r, F x‖ := norm_sub_le _ _
    _ ≤ ‖G r‖+‖G l‖ + ‖∫ x in l..r, F x‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ _ := by linarith [hF]
end TuranConvex
