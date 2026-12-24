module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TuranConvex.CompareShapeVariationRadialScalingDerivative

public section
namespace TuranConvex

theorem compareShapeVariation_actualSphereChordalBound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (G : E → E) (B M : ℝ) (hB : 0 ≤ B)
    (hval : ∀ x : E, ‖x‖ = 1 → |F x| ≤ B)
    (hgrad : ∀ x : E, ‖x‖ = 1 → ‖G x‖ ≤ M)
    (hF : ∀ x : E, ‖x‖ = 1 →
      HasFDerivAt (fun y : E => F (‖y‖⁻¹ • y)) (innerSL ℝ (G x)) x)
    (θ v : E) (hθ : ‖θ‖ = 1) (hv : ‖v‖ = 1) :
    |F v-F θ| ≤ max (2*B) (2*M) * ‖v-θ‖ := by
  let d := v-θ
  by_cases hd : ‖d‖ ≤ 1
  · let q : ℝ → E := fun r => θ + r • d
    let f : E → ℝ := fun y => F (‖y‖⁻¹ • y)
    have hlow : ∀ r ∈ Set.Icc (0:ℝ) 1, (1:ℝ)/2 ≤ ‖q r‖ := by
      intro r hr
      have hr₀ := hr.1
      have hr₁ := hr.2
      by_cases ha : r ≤ (1:ℝ)/2
      · have hh : ‖θ‖ ≤ ‖q r‖ + ‖r • d‖ := by
          simpa only [q, add_sub_cancel_right] using norm_sub_le (q r) (r • d)
        rw [hθ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₀] at hh
        have hm := mul_le_mul_of_nonneg_left hd hr₀
        linarith
      · have hother : q r = v - (1-r) • d := by
          change θ + r • d = v - (1-r) • d
          rw [sub_smul, one_smul, sub_sub, sub_sub_cancel]
        have hh : ‖v‖ ≤ ‖q r‖ + ‖(1-r) • d‖ := by
          simpa only [hother, sub_add_cancel] using norm_add_le (q r) ((1-r) • d)
        have hb : 0 ≤ 1-r := sub_nonneg.mpr hr₁
        rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at hh
        have hm := mul_le_mul_of_nonneg_left hd hb
        linarith
    let j : ℝ → ℝ := fun r => f (q r)
    let dj : ℝ → ℝ := fun r =>
      ‖q r‖⁻¹ * inner ℝ (G (‖q r‖⁻¹ • q r)) d
    have hj : ∀ r ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt j (dj r) (Set.Icc 0 1) r := by
      intro r hr
      have hl := hlow r hr
      have hp : 0 < ‖q r‖ := by linarith
      have hn : ‖‖q r‖⁻¹ • q r‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      have hD := compareShapeVariation_radialExtensionDerivative_positiveScale
        F (q r) (G (‖q r‖⁻¹ • q r)) (norm_pos_iff.mp hp) (hF _ hn)
      have hq : HasDerivAt q d r := by
        have hq' : HasDerivAt (fun t : ℝ => t • d) d r := by
          simpa only [id, one_smul] using (hasDerivAt_id r).smul_const d
        have hadd := HasDerivAt.add (hasDerivAt_const r θ) hq'
        change HasDerivAt (fun t : ℝ => θ + t • d) (0+d) r at hadd
        change HasDerivAt (fun t : ℝ => θ + t • d) d r
        simpa only [zero_add] using hadd
      have h := hD.comp_hasDerivAt r hq
      change HasDerivAt j (dj r) r at h
      exact h.hasDerivWithinAt
    have hb : ∀ r ∈ Set.Ico (0:ℝ) 1, ‖dj r‖ ≤ (2*M)*‖d‖ := by
      intro r hr
      have hl := hlow r ⟨hr.1, hr.2.le⟩
      have hp : 0 < ‖q r‖ := by linarith
      have hn : ‖‖q r‖⁻¹ • q r‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      have hi : ‖q r‖⁻¹ ≤ 2 := by
        rw [inv_eq_one_div]
        exact (div_le_iff₀ hp).2 (by linarith)
      have hab := (abs_real_inner_le_norm (G (‖q r‖⁻¹ • q r)) d).trans
        (mul_le_mul_of_nonneg_right (hgrad _ hn) (norm_nonneg d))
      rw [Real.norm_eq_abs]
      dsimp only [dj]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
      have hm := mul_le_mul hi hab (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      simpa only [mul_assoc] using hm
    have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hj hb
    have h₀ : q 0 = θ := by simp [q]
    have h₁ : q 1 = v := by simp [q, d, add_comm θ]
    change ‖f (q 1)-f (q 0)‖ ≤ (2*M)*‖d‖ at hh
    rw [h₁, h₀] at hh
    have hh' : |F v-F θ| ≤ (2*M)*‖d‖ := by
      simpa only [f, hv, hθ, inv_one, one_smul, Real.norm_eq_abs] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have hd₁ : 1 ≤ ‖d‖ := (lt_of_not_ge hd).le
    calc
      |F v-F θ| ≤ |F v|+|F θ| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (F v) (-F θ)
      _ ≤ 2*B := by linarith [hval v hv, hval θ hθ]
      _ ≤ (2*B)*‖d‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ (mul_nonneg (by norm_num) hB)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

end TuranConvex
