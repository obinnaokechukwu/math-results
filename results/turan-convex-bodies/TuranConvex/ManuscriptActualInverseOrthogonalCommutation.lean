module
public import TuranConvex.ManuscriptLiteralFourierInversePositiveActual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptLpTwoDenseDomain
import TuranConvex.ManuscriptActualInverseOrthogonalDenseRepresentatives

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_inverse_orthogonal_commutes
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let U := (manuscript_literalFourier_actual_Lp2_equiv d).symm
    let P := Lp.compMeasurePreserving L L.measurePreserving
    U (P u) = P (U u) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let V := Lp ℂ 2 μ
  let U := (manuscript_literalFourier_actual_Lp2_equiv d).symm
  let P : V →+ V := Lp.compMeasurePreserving L L.measurePreserving
  let D : Set V := (manuscript_Lp2_integrable_submodule μ : Set V)
  let F : V → V := fun v => U (P v)
  let G : V → V := fun v => P (U v)
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hP : Continuous P := (Lp.isometry_compMeasurePreserving L.measurePreserving).continuous
  have hC : IsClosed {v : V | F v = G v} :=
    isClosed_eq (U.continuous.comp hP) (hP.comp U.continuous)
  have hsub : D ⊆ {v : V | F v = G v} := by
    intro v hv
    have hI := (manuscript_Lp2_mem_integrable_submodule_iff μ v).mp hv
    have h := manuscript_actual_inverse_orthogonal_commutes_on_integrable L v hI (Lp.memLp v)
    change U (P v) = P (U v)
    simpa only [Lp.toLp_coeFn] using h
  exact closure_minimal hsub hC (manuscript_Lp2_integrable_submodule_dense_by_threshold μ u)

public theorem manuscript_actual_inverse_preserves_orthogonal_ae_invariance
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf₂ : MemLp f 2 volume)
    (hRot : (f ∘ L) =ᵐ[volume] f) :
    let v := (manuscript_literalFourier_actual_Lp2_equiv d).symm (hf₂.toLp f)
    ((fun x => v x) ∘ L) =ᵐ[volume] (fun x => v x) := by
  let U := (manuscript_literalFourier_actual_Lp2_equiv d).symm
  let P : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →+
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Lp.compMeasurePreserving L L.measurePreserving
  let u := hf₂.toLp f
  have hu : P u = u := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving u L.measurePreserving).trans
      ((L.measurePreserving.quasiMeasurePreserving.ae_eq_comp hf₂.coeFn_toLp).trans
        (hRot.trans hf₂.coeFn_toLp.symm))
  have h := manuscript_actual_inverse_orthogonal_commutes L u
  change U (P u) = P (U u) at h
  rw [hu] at h
  exact (Lp.coeFn_compMeasurePreserving (U u) L.measurePreserving).symm.trans
    (Filter.EventuallyEq.of_eq (congrArg (fun q : Lp ℂ 2 volume =>
      (fun x => q x)) h.symm))

end TuranConvex
