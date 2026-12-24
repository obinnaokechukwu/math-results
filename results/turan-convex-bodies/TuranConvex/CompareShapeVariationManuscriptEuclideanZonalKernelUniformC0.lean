module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanCapAndKernelCenterIndependent
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum
import TuranConvex.CompareShapeVariationZonalKernelCapConcentration
import TuranConvex.CompareShapeVariationZonalKernelUniformC0

public section
open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

theorem compareShapeVariation_manuscriptEuclideanZonalKernelUniformC0
    (d : ℕ) (hd : 0 < d)
    (x₀ : sphere (0:EuclideanSpace ℝ (Fin d)) 1)
    (f : C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (n : ℕ) (x y : sphere (0:E) 1) := ((1+inner ℝ (x:E) (y:E))/2)^n
    (∀ n x, 0 < ∫ y, K n x y ∂σ) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : sphere (0:E) 1,
        |(∫ y, K n x y*f y ∂σ)/(∫ y, K n x y ∂σ)-f x| < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  have hP := compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd
  have : IsProbabilityMeasure σ := hP.1
  have hdim : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
    rwa [finrank_euclideanSpace_fin]
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have : Measure.IsOpenPosMeasure σ :=
    Measure.isOpenPosMeasure_smul μ.toSphere (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  constructor
  · intro n x
    exact (compareShapeVariation_zonalKernel_capConcentration σ x (1/2)
      (by norm_num) (by norm_num) n).1
  · exact compareShapeVariation_zonalKernel_uniformC0 σ x₀
      (fun x r => (compareShapeVariation_manuscriptEuclideanCapAndKernelCenterIndependent
        d hd r 0 x x₀).1) f

end TuranConvex
