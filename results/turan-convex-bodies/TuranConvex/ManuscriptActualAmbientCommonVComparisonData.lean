module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.LiteralFourierAmbientCancellation
import TuranConvex.ManuscriptLiteralNormalizedProfileParseval
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ComplexConjugate

namespace TuranConvex

/-- Authentic ambient operands of the line 827 L baseline: the same compact
mean-zero V cancels against the body indicator Fourier profile, and its
spectral energy has the exact b/(2π)^D normalization. -/
public theorem manuscript_actual_ambient_common_V_comparison_data
    {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin (d+1)))) (hL : IsCompact L)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ L)
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVC : Continuous V)
    (hVS : tsupport V ⊆ closedBall 0 (1/2)) (hVI : Integrable V)
    (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume) (hV0 : (∫ x, V x) = 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (L.indicator (fun _ : E => (↑((μ.real L)⁻¹) : ℂ)))
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    let R := fun ξ => (F ξ * conj (Θ ξ)).re
    Integrable R μ ∧ (∫ ξ, R ξ ∂μ) = 0 ∧
      Integrable (fun ξ => ‖F ξ‖^2) μ ∧
      (b * ((2*Real.pi)^(d+1))⁻¹) * (∫ ξ, ‖F ξ‖^2 ∂μ) =
        b * ∫ x, (V x)^2 ∂μ := by
  intro E μ b Θ F R
  let D : E → ℂ := fun x => (V x : ℂ)
  obtain ⟨hCross,hZero⟩ :=
    manuscript_literal_ambient_cancellation L hL hHalf V hVC hVS hV0
  change Integrable (fun ξ : E => Θ ξ * conj (F ξ)) μ at hCross
  change (∫ ξ : E, Θ ξ * conj (F ξ) ∂μ) = 0 at hZero
  have hReal (ξ : E) : (Θ ξ * conj (F ξ)).re = R ξ := by
    change (Θ ξ * conj (F ξ)).re = (F ξ * conj (Θ ξ)).re
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hRealI : Integrable R μ := hCross.re.congr (ae_of_all _ hReal)
  have hReal0 : (∫ ξ, R ξ ∂μ) = 0 := by
    rw [← integral_congr_ae (ae_of_all μ hReal)]
    calc
      _ = (∫ ξ : E, Θ ξ * conj (F ξ) ∂μ).re := integral_re hCross
      _ = 0 := by rw [hZero,Complex.zero_re]
  obtain ⟨hSpectral,hParseval⟩ :=
    manuscript_literal_normalized_profile_parseval D hVI.ofReal hV₂ 1 zero_lt_one
  have hNormI : Integrable (fun ξ => ‖F ξ‖^2) μ := by
    simpa only [inv_one,Complex.ofReal_one,one_mul] using hSpectral
  have hE : (∫ x, (V x)^2 ∂μ) =
      ((2*Real.pi)^(d+1))⁻¹ * ∫ ξ, ‖F ξ‖^2 ∂μ := by
    simpa only [D,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_one,
      Complex.ofReal_one,one_mul] using hParseval
  exact ⟨hRealI,hReal0,hNormI,by rw [mul_assoc, ← hE]⟩

end TuranConvex
