module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptActualLatitudeChartPoint
import TuranConvex.ManuscriptActualLatitudeTransverseNormalizedTest
import TuranConvex.ManuscriptLatitudeWeightedPlaneEliminateRadial

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- Exact actual transverse fibre integral after the true normalized planar latitude change. -/
public theorem manuscript_actual_latitude_transverse_fibre_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) (θ : E) (hθ : ‖θ‖ = 1) (v : E) (hv : ‖v‖ = 1)
    (hperp : inner ℝ θ v = 0) (f : E → ℂ) (hf : Continuous f) :
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
    let Y := Ioo (-1:ℝ) 1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    let a : ℝ := 1/((m:ℝ)+2)
    let X := fun z : ℝ × ℝ => z.1 • θ+z.2 • v
    let G := fun y : ℝ => f (y • θ+k y • v)
    IsFiniteMeasure η →
      (∫ z in V, z.2^m • f (‖X z‖⁻¹ • X z)) = a • ∫ y, G y ∂β := by
  intro V η Y k β a X G hη
  let T := fun z : ℝ × ℝ => f (‖X z‖⁻¹ • X z)
  have hX : Continuous X :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  obtain ⟨hT,heT⟩ := transverseNormalizedTest m X hX f hf hη
  have hChart (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (y : ℝ) (hy : y ∈ Y) :
      T (r*y,r*k y) = G y := by
    have hCoord := (actualLatitudeChartPoint θ hθ v hv hperp r y hr.1 hy.1 hy.2).2
    exact congrArg f hCoord
  exact heT.symm.trans (manuscript_latitude_weighted_plane_eliminate_radial m T
    G hT hChart)

end TuranConvex
