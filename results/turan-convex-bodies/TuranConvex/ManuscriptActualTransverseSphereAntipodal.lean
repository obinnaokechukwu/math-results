module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Metric MeasureTheory
open scoped Pointwise

namespace TuranConvex

/-- Reflection of the actual transverse Haar sphere, derived from the
physical cone and the true ambient Haar reflection. This includes the
one-dimensional transverse space (two-point sphere). -/
public theorem manuscript_actual_transverse_sphere_antipodal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    let S := sphere (0:E) 1
    let N := fun ω : S => (⟨-(ω:E), by
      rw [mem_sphere_zero_iff_norm,norm_neg]
      exact mem_sphere_zero_iff_norm.mp ω.property⟩ : S)
    MeasurePreserving N (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  intro S N
  let μ : Measure E := volume
  have hN : Measurable N := (continuous_neg.comp continuous_subtypeVal).measurable.subtype_mk
  have hNN (ω : S) : N (N ω) = ω := by
    apply Subtype.ext
    exact neg_neg (ω:E)
  have hEmb : MeasurableEmbedding (fun x : E => -x) :=
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toHomeomorph.measurableEmbedding
  have hMP : MeasurePreserving (fun x : E => -x) μ μ :=
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving
  have hμ (A : Set E) : μ ((fun x : E => -x) ⁻¹' A) = μ A :=
    (hEmb.map_apply μ A).symm.trans (congrArg (fun ν : Measure E => ν A) hMP.map_eq)
  refine ⟨hN,?_⟩
  ext t ht
  rw [Measure.map_apply hN ht, μ.toSphere_apply' (hN ht), μ.toSphere_apply' ht]
  let R := Ioo (0:ℝ) 1
  have hSet : R • (Subtype.val '' (N ⁻¹' t)) =
      (fun x : E => -x) ⁻¹' (R • (Subtype.val '' t)) := by
    ext x
    change x ∈ R • (Subtype.val '' (N ⁻¹' t)) ↔ -x ∈ R • (Subtype.val '' t)
    rw [Set.mem_smul,Set.mem_smul]
    constructor
    · rintro ⟨r,hr,z,⟨ω,hw,rfl⟩,hz⟩
      refine ⟨r,hr,(N ω:E),⟨N ω,hw,rfl⟩,?_⟩
      change r • (-(ω:E)) = -x
      rw [smul_neg,hz]
    · rintro ⟨r,hr,z,⟨ω,hw,rfl⟩,hz⟩
      refine ⟨r,hr,(N ω:E),⟨N ω,?_,rfl⟩,?_⟩
      · change N (N ω) ∈ t
        rw [hNN ω]
        exact hw
      · change r • (-(ω:E)) = x
        rw [smul_neg,hz,neg_neg]
  rw [hSet,hμ]

end TuranConvex
