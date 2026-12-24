module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptSphericalConeTransverseWeightedSector
import TuranConvex.ManuscriptActualLatitudeWeightedSectorCancellation

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- Actual conditional latitude formula for the original spherical Haar
measure. The inside integral is over the true transverse Haar sphere,
the outside angular measure uses the exact density from the physical
Jacobian, and the actual ambient dimension cancels the true radial mass. -/
public theorem manuscript_actual_spherical_haar_latitude
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2 ≤ Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖ = 1)
    (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let σ := (volume : Measure W).toSphere
    let Y := Ioo (-1:ℝ) 1
    let m := Module.finrank ℝ W-1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    (∫ e : sphere (0:E) 1, f (e:E) ∂(volume : Measure E).toSphere) =
      ∫ y, (∫ ω : S, f (y • θ+k y • (ω.val:E)) ∂σ) ∂β := by
  exact (manuscript_spherical_cone_transverse_weighted_sector hDim θ hθ f hf).trans
    (manuscript_actual_latitude_weighted_sector_cancellation hDim θ hθ f hf)

end TuranConvex
