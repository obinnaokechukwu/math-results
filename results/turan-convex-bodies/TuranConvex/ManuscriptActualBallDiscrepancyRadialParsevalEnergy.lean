module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.CompareShapeVariationManuscriptLiteralFourierParseval
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_ball_discrepancy_radial_parseval_and_energy
    {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℂ)
    (hD₁ : Integrable D) (hD₂ : MemLp D 2 volume) (b : ℝ) (hb : 0 ≤ b)
    (w : ℝ → ℂ) (R : ℝ → ℝ)
    (hDF : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ = (b : ℂ) * w ‖ξ‖)
    (hR : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => R ‖ξ‖))
    (hbound : ∀ t : ℝ, ‖w t‖^2 ≤ R t) :
    let κ := ((2*Real.pi)^d)⁻¹
    let ν := (b * κ) * ∫ ξ : EuclideanSpace ℝ (Fin d), R ‖ξ‖
    (∫ x, ‖D x‖^2) =
      b * ((b * κ) * ∫ ξ : EuclideanSpace ℝ (Fin d), ‖w ‖ξ‖‖^2) ∧
    (∫ x, ‖D x‖^2) ≤ b * ν := by
  intro κ ν
  obtain ⟨hDFI, hP⟩ := compareShapeVariation_manuscriptLiteralFourier_parseval D hD₁ hD₂
  have hNorm (x : EuclideanSpace ℝ (Fin d)) :
      ‖compareShapeVariation_manuscriptLiteralFourier D x‖^2 = b^2 * ‖w ‖x‖‖^2 := by
    rw [hDF x, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb, mul_pow]
  have hκ : 0 ≤ κ := inv_nonneg.mpr
    (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
  constructor
  · calc
      _ = κ * ∫ x, ‖compareShapeVariation_manuscriptLiteralFourier D x‖^2 := hP
      _ = κ * ∫ x : EuclideanSpace ℝ (Fin d), b^2 * ‖w ‖x‖‖^2 := by
        exact congrArg (fun q : ℝ => κ*q) (integral_congr_ae (ae_of_all _ hNorm))
      _ = _ := by
        rw [integral_const_mul]
        ring
  · have hMono : (∫ x, ‖compareShapeVariation_manuscriptLiteralFourier D x‖^2) ≤
        ∫ x : EuclideanSpace ℝ (Fin d), b^2 * R ‖x‖ := by
      apply integral_mono hDFI (hR.const_mul _)
      intro x
      change ‖compareShapeVariation_manuscriptLiteralFourier D x‖^2 ≤ b^2 * R ‖x‖
      rw [hNorm]
      exact mul_le_mul_of_nonneg_left (hbound ‖x‖) (sq_nonneg b)
    calc
      _ = κ * ∫ x, ‖compareShapeVariation_manuscriptLiteralFourier D x‖^2 := hP
      _ ≤ κ * ∫ x : EuclideanSpace ℝ (Fin d), b^2 * R ‖x‖ :=
        mul_le_mul_of_nonneg_left hMono hκ
      _ = b * ν := by
        rw [integral_const_mul]
        change κ * (b^2 * ∫ x : EuclideanSpace ℝ (Fin d), R ‖x‖) =
          b * ((b*κ) * ∫ x : EuclideanSpace ℝ (Fin d), R ‖x‖)
        ring

end TuranConvex
