module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_radial_row_integrable_and_integral
    {d : ℕ} (g : ℝ → ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let ρ := Measure.volumeIoiPow d
    (Integrable (fun x : E => g ‖x‖) μ ↔ Integrable (fun r : Ioi (0 : ℝ) => g r) ρ) ∧
      (∫ x : E, g ‖x‖ ∂μ) = ν.real univ * ∫ r : Ioi (0 : ℝ), g r ∂ρ := by
  intro E μ ν ρ
  let S₀ := ({(0 : E)}ᶜ : Set E)
  let S := sphere (0 : E) 1
  let B := Ioi (0 : ℝ)
  let F := fun p : S × B => g p.2.val
  have hdim : Module.finrank ℝ E - 1 = d := by
    rw [finrank_euclideanSpace_fin,Nat.add_sub_cancel]
  have hS₀ : MeasurableSet S₀ := (measurableSet_singleton _).compl
  have hPres : MeasurePreserving (homeomorphUnitSphereProd E) (μ.comap (↑)) (ν.prod ρ) := by
    simpa only [ν,ρ,hdim] using μ.measurePreserving_homeomorphUnitSphereProd
  have hComp : F ∘ (homeomorphUnitSphereProd E) = fun x : S₀ => g ‖x.val‖ := by
    funext x
    simp only [Function.comp_apply,F,homeomorphUnitSphereProd_apply_snd_coe]
  constructor
  · calc
      _ ↔ IntegrableOn (fun x : E => g ‖x‖) S₀ μ := by
        rw [IntegrableOn,show S₀ = ({(0 : E)}ᶜ : Set E) from rfl,restrict_compl_singleton]
      _ ↔ Integrable (fun x : S₀ => g ‖x.val‖) (μ.comap (↑)) :=
        integrableOn_iff_comap_subtypeVal hS₀
      _ ↔ Integrable F (ν.prod ρ) := by
        rw [← hComp]
        exact hPres.integrable_comp_emb (Homeomorph.measurableEmbedding _)
      _ ↔ _ := Integrable.comp_snd_iff (μ := ν) (ν := ρ)
        (f := fun r : B => g r.val) (show ν ≠ 0 from μ.toSphere_ne_zero)
  · calc
      _ = ∫ x : S₀, g ‖x.val‖ ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap hS₀ (fun x : E => g ‖x‖),
          show S₀ = ({(0 : E)}ᶜ : Set E) from rfl,restrict_compl_singleton]
      _ = ∫ p : S × B, F p ∂(ν.prod ρ) := by
        have H : (∫ x : S₀, (F ∘ (homeomorphUnitSphereProd E)) x ∂(μ.comap (↑))) =
            ∫ p : S × B, F p ∂(ν.prod ρ) :=
          hPres.integral_comp (Homeomorph.measurableEmbedding _) F
        rw [hComp] at H
        exact H
      _ = _ := by
        simpa only [F,smul_eq_mul] using
          (integral_fun_snd (μ := ν) (ν := ρ) (fun r : B => g r))

end TuranConvex
