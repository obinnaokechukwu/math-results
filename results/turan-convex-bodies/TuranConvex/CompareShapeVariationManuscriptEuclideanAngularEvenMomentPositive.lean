module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanSphereProbabilityAndBinding
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public section
open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- The actual angular coefficient multiplying the radial 2j moment in the
finite-profile pairing is strictly positive, in the literal manuscript law. -/
theorem compareShapeVariation_manuscriptEuclideanAngularEvenMoment_pos
    (d : ℕ) (hd : 0 < d) (j : ℕ)
    (v : sphere (0:EuclideanSpace ℝ (Fin d)) 1) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    0 < ∫ θ, (inner ℝ (θ:EuclideanSpace ℝ (Fin d)) (v:EuclideanSpace ℝ (Fin d)))^(2*j) ∂σ := by
  let E := EuclideanSpace ℝ (Fin d)
  let T := sphere (0:E) 1
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let w := fun θ : sphere (0:E) 1 => (inner ℝ (θ:E) (v:E))^(2*j)
  change 0 < ∫ θ, w θ ∂σ
  have hP := compareShapeVariation_manuscriptEuclideanSphereProbabilityAndBinding d hd
  have : IsProbabilityMeasure σ := hP.1
  have hdim : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d))
    rwa [finrank_euclideanSpace_fin]
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have : Measure.IsOpenPosMeasure σ :=
    Measure.isOpenPosMeasure_smul μ.toSphere (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hw : Continuous w := (continuous_subtypeVal.inner continuous_const).pow _
  have hw0 : 0 ≤ w := by
    intro θ
    change 0 ≤ (inner ℝ (θ:E) (v:E))^(2*j)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hv : ‖(v:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using v.property
  have hOne : w v = 1 := by
    change (inner ℝ (v:E) (v:E))^(2*j) = 1
    rw [real_inner_self_eq_norm_sq,hv,one_pow,one_pow]
  exact hw.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace w) hw0 (show w v ≠ 0 from hOne.symm ▸ one_ne_zero)

end TuranConvex
