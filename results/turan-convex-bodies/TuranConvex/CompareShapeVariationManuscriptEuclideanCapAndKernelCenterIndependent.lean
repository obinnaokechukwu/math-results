module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereIsometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.CompareShapeVariationUnitSphereIsometryTransitive

public section
open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

theorem compareShapeVariation_manuscriptEuclideanCapAndKernelCenterIndependent
    (d : ℕ) (hd : 0 < d) (δ : ℝ) (n : ℕ)
    (x y : sphere (0:EuclideanSpace ℝ (Fin d)) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K := fun (z w : sphere (0:E) 1) => ((1+inner ℝ (z:E) (w:E))/2)^n
    σ (ball x δ) = σ (ball y δ) ∧
      (∫ w, K x w ∂σ) = ∫ w, K y w ∂σ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let K := fun (z w : sphere (0:E) 1) => ((1+inner ℝ (z:E) (w:E))/2)^n
  change σ (ball x δ) = σ (ball y δ) ∧
      (∫ w, K x w ∂σ) = ∫ w, K y w ∂σ
  obtain ⟨Q,hxy⟩ := compareShapeVariation_unitSphere_isometryTransitive x y
  let q := compareShapeVariation_sphereIsometry Q
  have hmp : MeasurePreserving q σ σ :=
    compareShapeVariation_manuscriptEuclideanSphere_isometry d hd Q
  have hpre : q ⁻¹' ball y δ = ball x δ := by
    ext z
    change dist (Q (z:E)) (y:E) < δ ↔ dist (z:E) (x:E) < δ
    rw [← hxy,Q.dist_map]
  refine ⟨?_,?_⟩
  · rw [← hpre]
    exact hmp.measure_preimage measurableSet_ball.nullMeasurableSet
  · have hK : Continuous (K y) :=
      ((continuous_const.add (continuous_const.inner continuous_subtypeVal)).div_const _).pow _
    have hSub := integral_map hmp.measurable.aemeasurable
      (hK.measurable.aestronglyMeasurable (μ := Measure.map q σ))
    rw [hmp.map_eq] at hSub
    have hCov : ∀ w, K y (q w) = K x w := by
      intro w
      change ((1+inner ℝ (y:E) (Q (w:E)))/2)^n =
        ((1+inner ℝ (x:E) (w:E))/2)^n
      rw [← hxy,Q.inner_map_map]
    exact (integral_congr_ae (Filter.Eventually.of_forall hCov)).symm.trans hSub.symm

end TuranConvex
