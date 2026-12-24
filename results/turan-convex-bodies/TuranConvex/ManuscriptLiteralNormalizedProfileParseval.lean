module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.CompareShapeVariationManuscriptLiteralFourierParseval
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

/-- The actual manuscript normalization of the literal physical transform.
The Parseval provider is a proof-only import; the conclusion uses its actual
Fourier definition, not an arbitrary spectral coordinate. -/
public theorem manuscript_literal_normalized_profile_parseval
    {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) → ℂ)
    (hQ₁ : Integrable Q) (hQ₂ : MemLp Q 2 volume) (b : ℝ) (hb : 0 < b) :
    let F := compareShapeVariation_manuscriptLiteralFourier Q
    let P := fun x => Complex.ofReal b⁻¹ * F x
    Integrable (fun x => ‖P x‖^2) ∧
      (∫ x, ‖Q x‖^2) =
        b * ((b * ((2 * Real.pi)^d)⁻¹) * ∫ x, ‖P x‖^2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := compareShapeVariation_manuscriptLiteralFourier Q
  let P := fun x => Complex.ofReal b⁻¹ * F x
  let κ := ((2 * Real.pi)^d)⁻¹
  change Integrable (fun x : E => ‖P x‖^2) ∧
      (∫ x, ‖Q x‖^2) = b * ((b * κ) * ∫ x, ‖P x‖^2)
  obtain ⟨hF,hParseval⟩ := compareShapeVariation_manuscriptLiteralFourier_parseval Q hQ₁ hQ₂
  have h (x : E) : ‖P x‖^2 = (b⁻¹)^2 * ‖F x‖^2 := by
    change ‖Complex.ofReal b⁻¹ * F x‖^2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), mul_pow]
  refine ⟨(hF.const_mul ((b⁻¹)^2)).congr (ae_of_all _ fun x => (h x).symm), ?_⟩
  have hI : (∫ x, ‖P x‖^2) = ∫ x, (b⁻¹)^2 * ‖F x‖^2 :=
    integral_congr_ae (ae_of_all _ h)
  rw [hI, integral_const_mul]
  let I : ℝ := ∫ x, ‖F x‖^2
  change (∫ x, ‖Q x‖^2) = b * ((b * κ) * ((b⁻¹)^2 * I))
  change (∫ x, ‖Q x‖^2) = κ * I at hParseval
  calc
    _ = κ * I := hParseval
    _ = (b * b⁻¹)^2 * (κ * I) := by rw [mul_inv_cancel₀ hb.ne', one_pow, one_mul]
    _ = _ := by ring

end TuranConvex
