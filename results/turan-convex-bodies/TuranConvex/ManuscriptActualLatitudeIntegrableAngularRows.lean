module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptActualLatitudeWeightedFiniteMeasures
import TuranConvex.ManuscriptActualLatitudeTransverseFibreIntegral
import TuranConvex.ManuscriptActualLatitudeTestIntegrable

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- The actual jointly integrable angular rows with the measured radial fibre equality. -/
public theorem manuscript_actual_latitude_integrable_angular_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (θ : E) (hθ : ‖θ‖ = 1) (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let σ := (volume : Measure W).toSphere
    let Y := Ioo (-1:ℝ) 1
    let m := Module.finrank ℝ W-1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let X := fun (ω : S) (z : ℝ × ℝ) => z.1 • θ+z.2 • (ω.val:E)
    let G := fun z : ℝ × S => f (z.1 • θ+k z.1 • (z.2.val:E))
    let a : ℝ := 1/((m:ℝ)+2)
    Integrable G (β.prod σ) ∧
      (∀ ω : S, (∫ z in V, z.2^m • f (‖X ω z‖⁻¹ • X ω z)) =
        a • ∫ y, G (y,ω) ∂β) := by
  intro W S σ Y m k β V X G a
  let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
  obtain ⟨hβfinite,hη⟩ := manuscript_actual_latitude_weighted_finite_measures m
  let _ : IsFiniteMeasure β := hβfinite
  have hβ : ∀ᵐ y ∂β, y ∈ Y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hG : Integrable G (β.prod σ) :=
    latitudeTestIntegrable θ hθ f hf β hβ
  refine ⟨hG,?_⟩
  intro ω
  have hV : ‖(ω.val:E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
  have hPerp : inner ℝ θ (ω.val:E) = 0 := ω.val.property
  exact manuscript_actual_latitude_transverse_fibre_integral m θ hθ (ω.val:E)
    hV hPerp f hf hη

end TuranConvex
