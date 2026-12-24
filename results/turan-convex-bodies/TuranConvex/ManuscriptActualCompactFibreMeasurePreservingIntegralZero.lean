module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptActualCompactFibreDerivativeIntegralZero

open Set MeasureTheory Filter
namespace TuranConvex

/-- Actual measured pullback of the compact-fibre derivative integral
through a supplied measure-preserving equivalence. No differential
regularity of the transverse parameter is needed. -/
public theorem manuscript_actual_compact_fibre_measure_preserving_integral_zero
    {W E : Type*} [MeasurableSpace W] [MeasurableSpace E]
    (ν : Measure W) [SFinite ν] (μ : Measure E)
    (b : (ℝ × W) ≃ᵐ E)
    (hPres : MeasurePreserving b ((volume : Measure ℝ).prod ν) μ)
    (F D : E → ℂ) (hFI : Integrable D μ)
    (R : ℝ) (hRpos : 0 < R)
    (hFDv : ∀ v : W, ∀ r : ℝ,
      HasDerivAt (fun u : ℝ => F (b (u,v))) (D (b (r,v))) r)
    (hFout : ∀ r : ℝ, ∀ v : W, R≤|r| → F (b (r,v))=0)
    (hDout : ∀ r : ℝ, ∀ v : W, R≤|r| → D (b (r,v))=0) :
    (∫ y : E, D y ∂μ)=0 := by
  have hI : Integrable (fun p : ℝ × W => D (b p))
      ((volume : Measure ℝ).prod ν) :=
    hPres.integrable_comp_of_integrable hFI
  have hIAE : ∀ᵐ v ∂ν,
      Integrable (fun r : ℝ => D (b (r,v))) (volume : Measure ℝ) := hI.prod_left_ae
  have hZero : ∀ᵐ v ∂ν,
      (∫ r : ℝ, D (b (r,v)))=0 := by
    filter_upwards [hIAE] with v hv
    have hNegR : R≤|(-R:ℝ)| := by
      rw [abs_neg]
      exact le_abs_self R
    exact manuscript_actual_compact_fibre_derivative_integral_zero
      (fun r : ℝ => F (b (r,v))) (fun r : ℝ => D (b (r,v)))
      R hRpos (hFDv v) hv (hFout (-R) v hNegR)
      (hFout R v (le_abs_self R)) (fun r hr => hDout r v hr)
  calc
    (∫ y : E, D y ∂μ) =
        ∫ p : ℝ × W, D (b p) ∂((volume : Measure ℝ).prod ν) :=
      (hPres.integral_comp' (f := b) D).symm
    _ = ∫ v : W, (∫ r : ℝ, D (b (r,v))) ∂ν := integral_prod_symm _ hI
    _ = ∫ v : W, (0:ℂ) ∂ν := integral_congr_ae hZero
    _ = _ := by simp

end TuranConvex
