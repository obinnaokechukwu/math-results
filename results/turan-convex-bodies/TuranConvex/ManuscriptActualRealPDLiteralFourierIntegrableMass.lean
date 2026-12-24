module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualRealPDLiteralFourierNonnegative
import TuranConvex.ManuscriptActualNonnegativeFourierIntegrable

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_real_PD_literal_fourier_integrable_mass
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : Continuous f) (hfI : Integrable f) (hf0 : f 0 = 1)
    (hPD : ManuscriptRealPositiveDefinite f) :
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
    Function.Even F ∧ (∀ ξ, (F ξ).im = 0) ∧ (∀ ξ, 0 ≤ (F ξ).re) ∧
      Integrable F ∧ (∫ ξ, (F ξ).re) = (2*Real.pi)^d := by
  intro F
  obtain ⟨he,hr,hp⟩ := manuscript_actual_real_PD_literal_Fourier_nonnegative f hf hfI hf0 hPD
  have hb (x : EuclideanSpace ℝ (Fin d)) : ‖(f x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2 x
  obtain ⟨hI,hM⟩ := manuscript_actual_nonnegative_Fourier_integrable
    (fun x => (f x : ℂ)) hfI.ofReal (Complex.continuous_ofReal.comp hf) 1 hb hr hp
  have H : (∫ ξ, (F ξ).re) = (2*Real.pi)^d := by
    simpa only [hf0,Complex.ofReal_re,mul_one] using hM
  exact ⟨he,hr,hp,hI,H⟩

end TuranConvex
