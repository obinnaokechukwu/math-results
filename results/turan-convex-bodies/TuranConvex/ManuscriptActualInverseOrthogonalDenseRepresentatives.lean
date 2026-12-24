module
public import TuranConvex.ManuscriptLiteralFourierInversePositiveActual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptPhysicalFourierOrthogonalCovariance

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_inverse_orthogonal_commutes_on_integrable
    {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume) :
    let U := (manuscript_literalFourier_actual_Lp2_equiv d).symm
    let P := Lp.compMeasurePreserving L L.measurePreserving
    U (P (hg₂.toLp g)) = P (U (hg₂.toLp g)) := by
  let U := (manuscript_literalFourier_actual_Lp2_equiv d).symm
  let P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →+
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compMeasurePreserving L L.measurePreserving
  let M (v : EuclideanSpace ℝ (Fin d)) :=
    (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
      ∫ ξ, Complex.exp ((↑(inner ℝ ξ v) : ℂ) * Complex.I) * g ξ
  have hLg₁ : Integrable (g ∘ L) := L.measurePreserving.integrable_comp_of_integrable hg₁
  let hLg₂ := hg₂.comp_measurePreserving L.measurePreserving
  have hRep : P (hg₂.toLp g) = hLg₂.toLp (g ∘ L) :=
    Lp.toLp_compMeasurePreserving hg₂ L.measurePreserving
  change U (P (hg₂.toLp g)) = P (U (hg₂.toLp g))
  rw [hRep]
  apply Lp.ext
  have hLeft := manuscript_literalFourier_actual_Lp2_inverse_rep (g ∘ L) hLg₁ hLg₂
  have hRight : P (U (hg₂.toLp g)) =ᵐ[volume] (M ∘ L) :=
    (Lp.coeFn_compMeasurePreserving (U (hg₂.toLp g)) L.measurePreserving).trans
      (L.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (manuscript_literalFourier_actual_Lp2_inverse_rep g hg₁ hg₂))
  refine hLeft.trans (Filter.EventuallyEq.trans ?_ hRight.symm)
  exact ae_of_all _ fun v => by
    have H := manuscript_physical_fourier_integral_orthogonal_covariance L g v 1
    simp only [one_mul] at H
    exact congrArg (fun z : ℂ => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) * z) H

end TuranConvex
