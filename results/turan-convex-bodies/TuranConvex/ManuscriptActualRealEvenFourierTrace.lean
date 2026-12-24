module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptPhysicalFourierOrthogonalCovariance
import TuranConvex.ManuscriptLiteralFourierInversePair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_real_even_Fourier_trace
    {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) (hVE : Function.Even V) :
    let E := EuclideanSpace ℝ (Fin d)
    let D : E → ℂ := fun x => (V x : ℂ)
    let F := compareShapeVariation_manuscriptLiteralFourier D
    Function.Even F ∧ (∀ ξ, conj (F ξ) = F ξ) ∧
      F 0 = ((∫ x, V x : ℝ) : ℂ) := by
  intro E D F
  have hEven : Function.Even D := fun x => congrArg Complex.ofReal (hVE x)
  have hF : Function.Even F := by
    intro ξ
    let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have H := manuscript_physical_fourier_integral_orthogonal_covariance L D ξ (-1)
    change (∫ x : E, Complex.exp ((↑((-1:ℝ)*inner ℝ x ξ) : ℂ)*Complex.I)*D (-x)) =
      ∫ x : E, Complex.exp ((↑((-1:ℝ)*inner ℝ x (-ξ)) : ℂ)*Complex.I)*D x at H
    simp only [neg_one_mul] at H
    calc
      F (-ξ) = ∫ x : E, Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*D (-x) := H.symm
      _ = F ξ := by
        change _ = ∫ x : E, Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*D x
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*D (-x) =
            Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*D x
          rw [hEven x]
  refine ⟨hF,?_,?_⟩
  · intro ξ
    have hConj : (fun x : E => conj (D x)) = D := by
      funext x
      exact Complex.conj_ofReal _
    have H := manuscript_literalFourier_conj_positive_phase D ξ
    rw [hConj] at H
    have hPhase : (∫ x : E, Complex.exp ((↑(inner ℝ x ξ) : ℂ)*Complex.I)*D x) = F (-ξ) := by
      change _ = ∫ x : E, Complex.exp ((↑(-inner ℝ x (-ξ)) : ℂ)*Complex.I)*D x
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change Complex.exp ((↑(inner ℝ x ξ) : ℂ)*Complex.I)*D x =
          Complex.exp ((↑(-inner ℝ x (-ξ)) : ℂ)*Complex.I)*D x
        rw [inner_neg_right,neg_neg]
    exact H.trans (hPhase.trans (hF ξ))
  · change compareShapeVariation_manuscriptLiteralFourier D 0 = _
    rw [compareShapeVariation_manuscriptLiteralFourier]
    have H : (fun x : E => Complex.exp ((↑(-inner ℝ x 0) : ℂ)*Complex.I)*D x) = D := by
      funext x
      rw [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    rw [H]
    exact integral_complex_ofReal (f := V)

end TuranConvex
