module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.ManuscriptActualCompactAffineLineDerivativeRows
import TuranConvex.ManuscriptActualCompactFibreMeasurePreservingIntegralZero

open Set MeasureTheory Filter
namespace TuranConvex

/-- The literal directional derivative integral vanishes for a
differentiable compactly supported physical function whose directional
derivative is integrable. This distinct proof uses the actual unit-axis
Haar chart, almost-everywhere integrable fibres, and one-dimensional
FTC; continuity of the derivative is not required. -/
public theorem manuscript_actual_axis_compact_derivative_integral_zero_from_HaarFTC
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (θ : E) (hθ : ‖θ‖=1) (F : E → ℂ)
    (hFD : Differentiable ℝ F) (hFC : HasCompactSupport F)
    (hFI : Integrable (fun y : E => fderiv ℝ F y θ) (volume : Measure E)) :
    (∫ y : E, fderiv ℝ F y θ ∂(volume : Measure E))=0 := by
  let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
  obtain ⟨_,e,he,_,hMP⟩ := manuscript_spherical_axis_tangent_haar θ hθ
  let b : (ℝ × W) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (ℝ × W)).trans e.toMeasurableEquiv
  have hb (r : ℝ) (v : W) : b (r,v) = r • θ + (v:E) := he r v
  have hPres : MeasurePreserving b
      ((volume : Measure ℝ).prod (volume : Measure W)) (volume : Measure E) := hMP
  let D := fun y : E => fderiv ℝ F y θ
  obtain ⟨R,hRpos,hRows⟩ :=
    manuscript_actual_compact_affine_line_derivative_rows θ hθ F hFD hFC
  refine manuscript_actual_compact_fibre_measure_preserving_integral_zero
    (volume : Measure W) (volume : Measure E) b hPres F D hFI R hRpos ?_ ?_ ?_
  · intro v r
    simpa only [hb] using (hRows (v:E) v.property).1 r
  · intro r v hr
    simpa only [hb] using (hRows (v:E) v.property).2.1 r hr
  · intro r v hr
    simpa only [hb] using (hRows (v:E) v.property).2.2 r hr

end TuranConvex
