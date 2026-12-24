module
public import TuranConvex.CompareShapeVariationNormalizedWeightTransportDerivative
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereIsometry
import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding
import TuranConvex.CompareShapeVariationZonalKernelCapConcentration
import TuranConvex.CompareShapeVariationZonalKernelChordalBounds
import Mathlib.Tactic.NormNum

public section
open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- Commutation at the true normalized sphere law, using any certified
compact-norm derivative of the very same isometry orbit. -/
theorem compareShapeVariation_manuscriptZonalKernel_orbitDerivative
    (d : ℕ) (hd : 0 < d)
    (Q : ℝ → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (f df : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (U : ℝ → C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hU : ∀ t y, U t y = f (compareShapeVariation_sphereIsometry (Q t) y))
    (hD : HasDerivAt U df 0)
    (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (x y : S) := ((1 + inner ℝ (x:E) (y:E))/2)^n
    let A (v : C(S,ℝ)) (z : S) := (∫ y, K z y*v y ∂σ)/(∫ y, K z y ∂σ)
    HasDerivAt (fun t => A f (compareShapeVariation_sphereIsometry (Q t) x))
      (A df x) 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let q := fun t => compareShapeVariation_sphereIsometry (Q t)
  let K (z : S) : C(S,ℝ) :=
    ⟨fun y => ((1 + inner ℝ (z:E) (y:E))/2)^n,
      ((continuous_const.add (continuous_const.inner continuous_subtypeVal)).div_const _).pow _⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have : IsProbabilityMeasure σ :=
    (compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd).1
  have hdim : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
    rwa [finrank_euclideanSpace_fin]
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have : Measure.IsOpenPosMeasure σ :=
    Measure.isOpenPosMeasure_smul μ.toSphere (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have hMP (t : ℝ) : MeasurePreserving (q t) σ σ :=
    compareShapeVariation_manuscriptEuclideanSphere_isometry d hd (Q t)
  have hKq (t : ℝ) (z y : S) : K (q t z) (q t y) = K z y := by
    change ((1 + inner ℝ (Q t (z:E)) (Q t (y:E)))/2)^n =
      ((1 + inner ℝ (z:E) (y:E))/2)^n
    rw [(Q t).inner_map_map]
  have hK (z y : S) : 0 ≤ K z y :=
    (compareShapeVariation_zonalKernel_chordalBounds z y (1/2)
      (by norm_num) (by norm_num) n).1
  have hZ (z : S) : 0 < ∫ y, K z y ∂σ :=
    (compareShapeVariation_zonalKernel_capConcentration σ z (1/2)
      (by norm_num) (by norm_num) n).1
  exact compareShapeVariation_normalizedWeight_transportDerivative σ K q hMP hKq hK hZ
    f df U hU hD x

end TuranConvex
