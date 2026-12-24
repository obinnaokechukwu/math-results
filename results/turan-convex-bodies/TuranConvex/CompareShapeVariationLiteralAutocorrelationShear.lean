module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

/-- The actual correlation of the physical density, on its original
Lebesgue space. No Schwartz or Plancherel representative enters. -/
noncomputable def compareShapeVariation_literalAutocorrelation
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun t => ∫ x, f (x+t) * conj (f x)

noncomputable def compareShapeVariation_literalAutocorrelationShear (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

theorem compareShapeVariation_literalAutocorrelationShear_preserving (d : ℕ) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    MeasurePreserving (compareShapeVariation_literalAutocorrelationShear d) (μ.prod μ) (μ.prod μ) := by
  intro μ
  exact measurePreserving_add_prod μ μ

theorem compareShapeVariation_literalAutocorrelation_integrand_integrable
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (p.2+p.1)*conj (f p.2)) (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hbase : Integrable (fun p : E × E => f p.1 * conj (f p.2)) (volume.prod volume) := by
    refine (hf.norm.mul_prod hf.norm).mono ?_ ?_
    · exact hf.aestronglyMeasurable.comp_fst.mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with p
      simp only [norm_mul, Complex.norm_conj, Real.norm_of_nonneg (norm_nonneg (f p.1)),
        Real.norm_of_nonneg (norm_nonneg (f p.2)), le_refl]
  have h := (compareShapeVariation_literalAutocorrelationShear_preserving d).integrable_comp_of_integrable hbase
  have hfun :
      (fun p : E × E => f p.1 * conj (f p.2)) ∘ compareShapeVariation_literalAutocorrelationShear d =
        (fun p : E × E => f (p.2+p.1) * conj (f p.2)) := by
    funext p
    change f (p.1+p.2) * conj (f p.2) = f (p.2+p.1) * conj (f p.2)
    rw [add_comm p.1 p.2]
  rw [hfun] at h
  exact h

theorem compareShapeVariation_literalAutocorrelation_integrable
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f) :
    Integrable (compareShapeVariation_literalAutocorrelation f) :=
  (compareShapeVariation_literalAutocorrelation_integrand_integrable f hf).integral_prod_left

end TuranConvex
