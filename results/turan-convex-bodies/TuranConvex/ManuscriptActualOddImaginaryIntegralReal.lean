module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_odd_imaginary_integral_real
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (hOdd : Function.Odd (fun x => (f x).im)) :
    (∫ x, f x) = ((∫ x, (f x).re : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let h := fun x : E => (f x).im
  have hNeg : (∫ x, h (-x) ∂μ) = ∫ x, h x ∂μ :=
    by
    have hN : MeasurePreserving (fun x : E => -x) μ μ := by
      simpa only [LinearIsometryEquiv.coe_neg] using
        (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving
    exact hN.integral_comp (MeasurableEquiv.neg E).measurableEmbedding h
  have hZero : (∫ x, h x ∂μ) = 0 := by
    have H : (∫ x, h (-x) ∂μ) = -(∫ x, h x ∂μ) := by
      calc
        _ = ∫ x, -(h x) ∂μ := integral_congr_ae (ae_of_all μ hOdd)
        _ = _ := integral_neg _
    linarith only [hNeg,H]
  apply Complex.ext
  · change (∫ x, f x ∂μ).re = ((↑(∫ x, (f x).re ∂μ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact (Complex.reCLM.integral_comp_comm hf).symm
  · change (∫ x, f x ∂μ).im = ((↑(∫ x, (f x).re ∂μ) : ℂ)).im
    rw [Complex.ofReal_im]
    exact (Complex.imCLM.integral_comp_comm hf).symm.trans hZero

end TuranConvex
