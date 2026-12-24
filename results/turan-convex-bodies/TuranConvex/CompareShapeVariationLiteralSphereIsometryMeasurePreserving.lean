module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TuranConvex.CompareShapeVariationManuscriptUnitConeBindingLiteralToSphere
import TuranConvex.CompareShapeVariationActualVaryingConeMeasurable

public section
open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- The exact action of a real linear isometry on the actual unit sphere. -/
@[expose] def compareShapeVariation_sphereIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E ≃ₗᵢ[ℝ] E)
    (θ : sphere (0:E) 1) : sphere (0:E) 1 :=
  ⟨Q (θ:E), by
    have h : ‖(θ:E)‖ = 1 := by
      simpa only [mem_sphere,dist_eq_norm,sub_zero] using θ.property
    simpa only [mem_sphere,dist_eq_norm,sub_zero,Q.norm_map] using h⟩

theorem compareShapeVariation_literalSphereIsometry_measurePreserving
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E) (Q : E ≃ₗᵢ[ℝ] E) (hQ : MeasurePreserving Q μ μ) :
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    MeasurePreserving (compareShapeVariation_sphereIsometry Q) σ σ := by
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let q := compareShapeVariation_sphereIsometry Q
  let cone := fun S : Set (sphere (0:E) 1) =>
    {x : E | ∃ θ ∈ S, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = r • (θ:E)}
  let b := μ (closedBall (0:E) 1)
  change MeasurePreserving q σ σ
  have hqm : Measurable q := (hQ.measurable.comp measurable_subtypeVal).subtype_mk
  have hCone (A : Set (sphere (0:E) 1)) : cone (q ⁻¹' A) = Q ⁻¹' cone A := by
    ext x
    constructor
    · rintro ⟨θ,hθ,r,hr,hr1,rfl⟩
      change Q (r • (θ:E)) ∈ cone A
      exact ⟨q θ,hθ,r,hr,hr1,Q.map_smul r (θ:E)⟩
    · intro hx
      obtain ⟨ω,hω,r,hr,hr1,hEq⟩ := hx
      let θ := compareShapeVariation_sphereIsometry Q.symm ω
      have hqω : q θ = ω := by
        apply Subtype.ext
        exact Q.apply_symm_apply (ω:E)
      have hθ : θ ∈ q ⁻¹' A := by
        change q θ ∈ A
        rw [hqω]
        exact hω
      refine ⟨θ,hθ,r,hr,hr1,?_⟩
      apply Q.injective
      rw [Q.map_smul]
      exact hEq.trans (congrArg (fun y : E => r • y) (congrArg Subtype.val hqω).symm)
  have hb0 : b ≠ 0 := (Metric.measure_closedBall_pos μ (0:E) zero_lt_one).ne'
  have hbt : b ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨hqm,Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hqm hA]
  have hCA : MeasurableSet (cone A) :=
    compareShapeVariation_actualVaryingCone_measurable A hA (fun _ => 1) measurable_const
  have hBindPre := compareShapeVariation_manuscriptUnitConeBinding_literalToSphere
    μ hd (q ⁻¹' A) (hqm hA)
  have hBindA := compareShapeVariation_manuscriptUnitConeBinding_literalToSphere μ hd A hA
  change μ (cone (q ⁻¹' A)) = b * σ (q ⁻¹' A) at hBindPre
  change μ (cone A) = b * σ A at hBindA
  have heq : b * σ (q ⁻¹' A) = b * σ A := by
    rw [← hBindPre, hCone A, hQ.measure_preimage hCA.nullMeasurableSet, hBindA]
  have hh := congrArg (fun z : ℝ≥0∞ => b⁻¹*z) heq
  simpa only [ENNReal.inv_mul_cancel_left hb0 hbt] using hh

end TuranConvex
