module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptTwoSpectralDensitiesGlobalStability
import TuranConvex.ManuscriptRealComplexSpectralGap

open MeasureTheory

namespace TuranConvex

public structure ManuscriptSpectrumAngleReady {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (F : E → ℂ) (Ω : E → ℝ) (κ I m : ℝ) : Prop where
  real : ∀ x, (F x).im = 0
  nonneg : ∀ x, 0 ≤ (F x).re
  integrable : Integrable (fun x => (F x).re) μ
  mass : κ * (∫ x, (F x).re ∂μ) = 1
  pairing : Real.sqrt I*m ≤ κ * ∫ x, Real.sqrt (F x).re*Ω x ∂μ

public theorem manuscript_ready_spectral_angles_control_literal_gap
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (F G : E → ℂ) (Ω : E → ℝ)
    (κ m V I : ℝ) (hκ : 0 < κ) (hm : 0 ≤ m) (hV : 0 < V) (hI : V ≤ I)
    (hΩ : MemLp Ω 2 μ) (hΩM : κ * (∫ x, (Ω x)^2 ∂μ) = m)
    (hF : ManuscriptSpectrumAngleReady μ F Ω κ I m)
    (hG : ManuscriptSpectrumAngleReady μ G Ω κ V m) :
    κ * (∫ x, ‖F x-G x‖ ∂μ) ≤ 4 * Real.sqrt (1-V*m) := by
  rw [manuscript_real_complex_spectral_gap μ F G κ hF.real hG.real]
  exact manuscript_two_spectral_densities_global_stability μ
    (fun x => (F x).re) (fun x => (G x).re) Ω κ m V I
    hκ hm hV hI hF.integrable hG.integrable hF.nonneg hG.nonneg hF.mass hG.mass hΩ hΩM
    hF.pairing hG.pairing

end TuranConvex
