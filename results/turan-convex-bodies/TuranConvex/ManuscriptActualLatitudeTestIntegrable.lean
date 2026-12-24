module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualLatitudeChartPoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- Joint ordinary integrability of the actual latitude chart test
under the given finite latitude marginal and the genuine transverse
sphere measure. The final law supplies that exact finite marginal. -/
public theorem latitudeTestIntegrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (θ : E) (hθ : ‖θ‖ = 1) (f : E → ℂ) (hf : Continuous f)
    (β : Measure ℝ) [IsFiniteMeasure β] (hβ : ∀ᵐ y ∂β, y ∈ Ioo (-1:ℝ) 1) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let G := fun z : ℝ × S => f (z.1 • θ+Real.sqrt (1-z.1^2) • (z.2.val:E))
    Integrable G (β.prod (volume : Measure W).toSphere) := by
  intro W S G
  let μ : Measure W := volume
  let σ := μ.toSphere
  let k := fun y : ℝ => Real.sqrt (1-y^2)
  let H := fun z : ℝ × S => z.1 • θ+k z.1 • (z.2.val:E)
  have hV : Continuous (fun z : ℝ × S => (z.2.val:E)) :=
    (continuous_subtypeVal : Continuous (fun w : W => (w:E))).comp
      ((continuous_subtypeVal : Continuous (fun e : S => (e:W))).comp continuous_snd)
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hGc : Continuous G := hf.comp
    ((continuous_fst.smul continuous_const).add ((hk.comp continuous_fst).smul hV))
  have hβ₁ : ∀ᵐ z ∂β.prod σ, z.1 ∈ Ioo (-1:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := β) (ν := σ)).ae hβ
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  have hBound : ∀ᵐ z ∂β.prod σ, ‖G z‖ ≤ C := by
    filter_upwards [hβ₁] with z hz
    have hA : ‖(z.2.val:E)‖ = 1 := by
      exact (mem_sphere_zero_iff_norm.mp z.2.property)
    have hNorm : ‖H z‖ = 1 :=
      (actualLatitudeChartPoint θ hθ (z.2.val:E) hA
        (show inner ℝ θ (z.2.val:E) = 0 from z.2.val.property)
        1 z.1 zero_lt_one hz.1 hz.2).1
    exact hC (H z) (mem_closedBall_zero_iff.mpr hNorm.le)
  exact (integrable_const C).mono' hGc.measurable.aestronglyMeasurable hBound

end TuranConvex
