module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualPDFourierNonnegativeFromWindow
import TuranConvex.ManuscriptActualClosedUnitBallPSDWindowData
import TuranConvex.ManuscriptActualRealEvenFourierTrace

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_real_PD_literal_Fourier_nonnegative
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hfI : Integrable f)
    (hf0 : f 0 = 1) (hPD : ManuscriptRealPositiveDefinite f) :
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
    Function.Even F ∧ (∀ ξ, (F ξ).im = 0) ∧ (∀ ξ, 0 ≤ (F ξ).re) := by
  intro F
  let E := EuclideanSpace ℝ (Fin d)
  let B := closedBall (0 : E) 1
  let ρ := B.indicator (fun _ : E => (1 : ℝ))
  obtain ⟨hρM,hρI,hρ0,hMass,hρ₂,hEnergy⟩ := manuscript_actual_closed_unit_ball_PSD_window_data d
  obtain ⟨hFE,hFR,_⟩ := manuscript_actual_real_even_Fourier_trace f
    (manuscript_real_positive_definite_even_abs_le_one f hPD hf0).1
  refine ⟨hFE,fun ξ => Complex.conj_eq_iff_im.mp (hFR ξ),?_⟩
  exact manuscript_actual_PD_Fourier_nonnegative_from_window f hf hfI hf0 hPD
    ρ hρM hρI hρ0 hMass hρ₂ hEnergy

end TuranConvex
