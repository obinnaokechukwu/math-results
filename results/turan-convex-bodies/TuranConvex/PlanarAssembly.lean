module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import TuranConvex.QuadraticPanel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
public section
namespace TuranConvex
private noncomputable def verticalPart (s t l r : ℝ) : ℂ :=
  2*(t : ℂ)*(∫ x in l..r, panelPhase s x*(Real.sin (t*planarHeight x) : ℂ))
private noncomputable def firstBoundary (a b s t l r : ℝ) : ℂ :=
  -2*(panelB0 b s r*(Real.cos (t*panelHeight a b r) : ℂ) -
      panelB0 b s l*(Real.cos (t*panelHeight a b l) : ℂ))

private theorem part_error (a b s t l r : ℝ) (ht : 0<t) (hlr : l≤r)
    (hH : ∀ x ∈ Set.Icc l r, planarHeight x = panelHeight a b x)
    (hp : ∀ x ∈ Set.Icc l r, 1≤|panelSlope b x|) :
    ‖verticalPart s t l r - firstBoundary a b s t l r‖ ≤
        (2/t)*(2*(|s|+2)+(r-l)*(s^2+6*|s|+12)) := by
  have h := quadraticPanel_error_le a b s t l r ht hlr hp
  have eqI : (∫ x in l..r, panelPhase s x * (Real.sin (t*planarHeight x) : ℂ)) =
      ∫ x in l..r, panelPhase s x * (Real.sin (t*panelHeight a b x) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hlr] at hx
    simp only [hH x hx]
  simpa only [verticalPart,firstBoundary,eqI,neg_mul,sub_neg_eq_add] using h

private theorem part_adjacent (s t l m r : ℝ) :
    verticalPart s t l m + verticalPart s t m r = verticalPart s t l r := by
  have hc : Continuous (fun x ↦ panelPhase s x * (Real.sin (t*planarHeight x) : ℂ)) := by
    unfold panelPhase planarHeight
    fun_prop
  unfold verticalPart
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable l m) (hc.intervalIntegrable m r)]

private theorem phase_reflection (s x : ℝ) :
    panelPhase s (-x) + panelPhase s x = 2*(Real.cos (s*x) : ℂ) := by
  have e (y : ℝ) : panelPhase s y =
      (Real.cos (s*y) : ℂ) - (Real.sin (s*y) : ℂ)*Complex.I := by
    unfold panelPhase
    rw [show -Complex.I*(s : ℂ)*(y : ℂ) = ((-(s*y) : ℝ) : ℂ)*Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [sub_eq_add_neg]
  rw [e,e]
  simp only [mul_neg,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring
end TuranConvex
namespace TuranConvex
private theorem actual_panel_0 (s t : ℝ) (ht : 0 < t) :
    ‖verticalPart s t (-1/2) (-1/4) - firstBoundary (5/4) (2) s t (-1/2) (-1/4)‖ ≤
      (2/t)*(2*(|s|+2)+(1/4)*(s^2+6*|s|+12)) := by
  have H : ∀ x ∈ Set.Icc (-1/2 : ℝ) (-1/4), planarHeight x = panelHeight (5/4) (2) x := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold planarHeight panelHeight
    rw [abs_of_nonpos (by linarith : x ≤ 0), max_eq_right (by linarith)]
    ring
  have P : ∀ x ∈ Set.Icc (-1/2 : ℝ) (-1/4), 1 ≤ |panelSlope (2) x| := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold panelSlope
    rw [abs_of_nonneg (by linarith)]
    linarith
  convert part_error (5/4) (2) s t (-1/2) (-1/4) ht (by norm_num) H P using 1; ring

private theorem actual_panel_1 (s t : ℝ) (ht : 0 < t) :
    ‖verticalPart s t (-1/4) (0) - firstBoundary (1) (1) s t (-1/4) (0)‖ ≤
      (2/t)*(2*(|s|+2)+(1/4)*(s^2+6*|s|+12)) := by
  have H : ∀ x ∈ Set.Icc (-1/4 : ℝ) (0), planarHeight x = panelHeight (1) (1) x := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold planarHeight panelHeight
    rw [abs_of_nonpos (by linarith : x ≤ 0), max_eq_left (by linarith)]
    ring
  have P : ∀ x ∈ Set.Icc (-1/4 : ℝ) (0), 1 ≤ |panelSlope (1) x| := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold panelSlope
    rw [abs_of_nonneg (by linarith)]
    linarith
  convert part_error (1) (1) s t (-1/4) (0) ht (by norm_num) H P using 1; ring

private theorem actual_panel_2 (s t : ℝ) (ht : 0 < t) :
    ‖verticalPart s t (0) (1/4) - firstBoundary (1) (-1) s t (0) (1/4)‖ ≤
      (2/t)*(2*(|s|+2)+(1/4)*(s^2+6*|s|+12)) := by
  have H : ∀ x ∈ Set.Icc (0 : ℝ) (1/4), planarHeight x = panelHeight (1) (-1) x := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold planarHeight panelHeight
    rw [abs_of_nonneg (by linarith : 0 ≤ x), max_eq_left (by linarith)]
    ring
  have P : ∀ x ∈ Set.Icc (0 : ℝ) (1/4), 1 ≤ |panelSlope (-1) x| := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold panelSlope
    rw [abs_of_nonpos (by linarith)]
    linarith
  convert part_error (1) (-1) s t (0) (1/4) ht (by norm_num) H P using 1; ring

private theorem actual_panel_3 (s t : ℝ) (ht : 0 < t) :
    ‖verticalPart s t (1/4) (1/2) - firstBoundary (5/4) (-2) s t (1/4) (1/2)‖ ≤
      (2/t)*(2*(|s|+2)+(1/4)*(s^2+6*|s|+12)) := by
  have H : ∀ x ∈ Set.Icc (1/4 : ℝ) (1/2), planarHeight x = panelHeight (5/4) (-2) x := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold planarHeight panelHeight
    rw [abs_of_nonneg (by linarith : 0 ≤ x), max_eq_right (by linarith)]
    ring
  have P : ∀ x ∈ Set.Icc (1/4 : ℝ) (1/2), 1 ≤ |panelSlope (-2) x| := by
    intro x hx
    rcases hx with ⟨hl,hr⟩
    unfold panelSlope
    rw [abs_of_nonpos (by linarith)]
    linarith
  convert part_error (5/4) (-2) s t (1/4) (1/2) ht (by norm_num) H P using 1; ring

end TuranConvex
namespace TuranConvex
private theorem boundary_assembly (s t : ℝ) :
    firstBoundary (5/4) 2 s t (-1/2) (-1/4) +
    firstBoundary 1 1 s t (-1/4) 0 +
    firstBoundary 1 (-1) s t 0 (1/4) +
    firstBoundary (5/4) (-2) s t (1/4) (1/2) = (planarCosineModel s t : ℂ) := by
  have h0 : panelPhase s 0 = 1 := by simp [panelPhase]
  have he : firstBoundary (5/4) 2 s t (-1/2) (-1/4) +
      firstBoundary 1 1 s t (-1/4) 0+
      firstBoundary 1 (-1) s t 0 (1/4)+firstBoundary (5/4) (-2) s t (1/4) (1/2) =
      -4*(Real.cos t : ℂ) + (8/15)*(panelPhase s (-(1/4)) + panelPhase s (1/4)) *
        (Real.cos (t*(11/16)) : ℂ) + (2/3)*(panelPhase s (-(1/2))+panelPhase s (1/2)) := by
    norm_num [firstBoundary,panelB0,panelSlope,panelHeight,h0]
    ring
  rw [he, phase_reflection, phase_reflection]
  unfold planarCosineModel
  push_cast
  rw [show ((s : ℂ)/4+11*(t : ℂ)/16) = (s : ℂ)*(1/4) + (t : ℂ)*(11/16) by ring,
      show (-(s : ℂ)/4+11*(t : ℂ)/16) = -((s : ℂ)*(1/4)) + (t : ℂ)*(11/16) by ring,
      show (s : ℂ)/2 = (s : ℂ)*(1/2) by ring]
  simp only [Complex.cos_add, Complex.cos_neg, Complex.sin_neg]
  ring
end TuranConvex
namespace TuranConvex
/-- Exact finite-frequency asymptotic with explicit error for the vertical profile.
The separate two-dimensional slicing theorem identifies this profile with t² times the transform. -/
theorem planarVerticalProfile_error_le (s t : ℝ) (ht : 0 < t) :
    ‖planarVerticalProfile s t - (planarCosineModel s t : ℂ)‖ ≤
      2*(s^2+14*|s|+28)/t := by
  let R0 := verticalPart s t (-1/2) (-1/4) - firstBoundary (5/4) 2 s t (-1/2) (-1/4)
  let R1 := verticalPart s t (-1/4) 0 - firstBoundary 1 1 s t (-1/4) 0
  let R2 := verticalPart s t 0 (1/4) - firstBoundary 1 (-1) s t 0 (1/4)
  let R3 := verticalPart s t (1/4) (1/2) - firstBoundary (5/4) (-2) s t (1/4) (1/2)
  let c := (2/t)*(2*(|s|+2)+(1/4)*(s^2+6*|s|+12))
  have h0 : ‖R0‖ ≤ c := actual_panel_0 s t ht
  have h1 : ‖R1‖ ≤ c := actual_panel_1 s t ht
  have h2 : ‖R2‖ ≤ c := actual_panel_2 s t ht
  have h3 : ‖R3‖ ≤ c := actual_panel_3 s t ht
  have sub : planarVerticalProfile s t - (planarCosineModel s t : ℂ) = R0+R1+R2+R3 := by
    rw [← boundary_assembly]
    change verticalPart s t (-1/2) (1/2) - _ = _
    rw [← part_adjacent s t (-1/2) (1/4) (1/2), ← part_adjacent s t (-1/2) 0 (1/4),
      ← part_adjacent s t (-1/2) (-1/4) 0]
    dsimp only [R0,R1,R2,R3]
    ring
  rw [sub]
  calc
    ‖R0+R1+R2+R3‖ ≤ ‖R0+R1+R2‖ + ‖R3‖ := norm_add_le _ _
    _ ≤ (‖R0+R1‖+‖R2‖)+‖R3‖ := add_le_add_left (norm_add_le _ _) _
    _ ≤ ((‖R0‖+‖R1‖)+‖R2‖)+‖R3‖ :=
      add_le_add_left (add_le_add_left (norm_add_le _ _) _) _
    _ ≤ 4*c := by linarith only [h0,h1,h2,h3]
    _ = _ := by dsimp [c]; ring

end TuranConvex
