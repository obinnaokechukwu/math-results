module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_physical_polar_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℂ) (hf : Integrable f μ) :
    let ν := μ.toSphere
    let ρ := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
    let F := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : E))
    Integrable F (ν.prod ρ) ∧
      (∫ x, f x ∂μ) = ∫ θ, ∫ r, f ((r : ℝ) • (θ : E)) ∂ρ ∂ν := by
  let ν := μ.toSphere
  let ρ := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  let S := ({0}ᶜ : Set E)
  let e := (homeomorphUnitSphereProd E).toMeasurableEquiv
  let Φ : S → ℂ := fun x => f x.val
  let F := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : E))
  have hS : MeasurableSet S := (measurableSet_singleton (0 : E)).compl
  have hpres : MeasurePreserving e (μ.comap ((↑) : S → E)) (ν.prod ρ) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hΦ : Integrable Φ (μ.comap ((↑) : S → E)) :=
    (integrableOn_iff_comap_subtypeVal hS).mp hf.integrableOn
  have hF : Integrable F (ν.prod ρ) := by
    have hh := (MeasurePreserving.symm e hpres).integrable_comp_of_integrable hΦ
    change Integrable (fun p => f ((homeomorphUnitSphereProd E).symm p).val) (ν.prod ρ) at hh
    simpa only [homeomorphUnitSphereProd_symm_apply_coe, F] using hh
  refine ⟨hF, ?_⟩
  calc
    _ = ∫ x : S, Φ x ∂(μ.comap ((↑) : S → E)) := by
      rw [integral_subtype_comap hS f]
      change (∫ x, f x ∂μ) = ∫ x, f x ∂(μ.restrict ({0}ᶜ : Set E))
      rw [restrict_compl_singleton]
    _ = ∫ p, F p ∂(ν.prod ρ) := by
      have hh := (MeasurePreserving.symm e hpres).integral_comp' Φ
      change (∫ p, f ((homeomorphUnitSphereProd E).symm p).val ∂(ν.prod ρ)) =
        ∫ x : S, Φ x ∂(μ.comap ((↑) : S → E)) at hh
      simpa only [homeomorphUnitSphereProd_symm_apply_coe, F] using hh.symm
    _ = _ := integral_prod F hF

end TuranConvex
