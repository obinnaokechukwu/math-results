module

public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import Mathlib.Tactic.Ring

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

/-- Exact pointwise Fourier square of the actual physical autocorrelation,
using the manuscript's unscaled negative sign and Haar shear. -/
theorem compareShapeVariation_literalFourierAutocorrelation_square
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier
        (compareShapeVariation_literalAutocorrelation f) ξ =
      compareShapeVariation_manuscriptLiteralFourier f ξ *
        conj (compareShapeVariation_manuscriptLiteralFourier f ξ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let K (u : E) := Complex.exp ((↑(-inner ℝ u ξ) : ℂ) * Complex.I)
  let F (u : E) := K u * f u
  let J (p : E × E) := K p.1 * (f (p.2+p.1) * conj (f p.2))
  let T := compareShapeVariation_literalAutocorrelationShear d
  have hphase (u x : E) : K (u-x) = K u * conj (K x) := by
    dsimp only [K]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [inner_sub_left, map_mul, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_sub]
    rw [map_neg, Complex.conj_ofReal]
    ring
  have hcont : Continuous (fun p : E × E => K p.1) := by
    dsimp only [K]
    fun_prop
  have hInt : Integrable J (μ.prod μ) := by
    have h := compareShapeVariation_literalAutocorrelation_integrand_integrable f hf
    refine h.mono (hcont.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
    filter_upwards [] with p
    have hK : ‖K p.1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    dsimp only [J]
    simp only [norm_mul, hK, one_mul, le_refl]
  have hShear : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
    compareShapeVariation_literalAutocorrelationShear_preserving d
  have hA (p : E × E) : J p = F (T p).1 * conj (F (T p).2) := by
    change K p.1 * (f (p.2+p.1) * conj (f p.2)) =
      (K (p.1+p.2) * f (p.1+p.2)) * conj (K p.2 * f p.2)
    have hp := hphase (p.1+p.2) p.2
    rw [add_sub_cancel_right] at hp
    rw [hp, map_mul, add_comm p.2 p.1]
    ring
  change (∫ t : E, K t * ∫ x : E, f (x+t) * conj (f x) ∂μ ∂μ) =
    (∫ u : E, F u ∂μ) * conj (∫ x : E, F x ∂μ)
  calc
    (∫ t : E, K t * ∫ x : E, f (x+t) * conj (f x) ∂μ ∂μ) =
        ∫ t : E, ∫ x : E, J (t,x) ∂μ ∂μ := by
      simp only [J, integral_const_mul]
    _ = ∫ p, J p ∂(μ.prod μ) := (integral_prod J hInt).symm
    _ = ∫ p, F (T p).1 * conj (F (T p).2) ∂(μ.prod μ) :=
      integral_congr_ae (Filter.Eventually.of_forall hA)
    _ = ∫ p : E × E, F p.1 * conj (F p.2) ∂(μ.prod μ) :=
      hShear.integral_comp' (fun p : E × E => F p.1 * conj (F p.2))
    _ = (∫ u : E, F u ∂μ) * conj (∫ x : E, F x ∂μ) := by
      rw [integral_prod_mul F (fun x => conj (F x)), integral_conj]

end TuranConvex
