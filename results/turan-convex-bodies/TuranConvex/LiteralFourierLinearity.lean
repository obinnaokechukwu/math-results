module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory

namespace TuranConvex

public theorem literalFourier_add_const_mul
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hg : Integrable g) (c : ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier (fun x => f x + c * g x) ξ =
      compareShapeVariation_manuscriptLiteralFourier f ξ +
        c * compareShapeVariation_manuscriptLiteralFourier g ξ := by
  let E := EuclideanSpace ℝ (Fin d)
  let K (x : E) := Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I)
  have hK : Continuous K := by
    dsimp only [K]
    fun_prop
  have hnorm (x : E) : ‖K x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hmul {u : E → ℂ} (hu : Integrable u) : Integrable (fun x => K x * u x) := by
    refine hu.norm.mono' (hK.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by rw [norm_mul, hnorm, one_mul]
  change (∫ x, K x * (f x + c * g x)) =
    (∫ x, K x * f x) + c * ∫ x, K x * g x
  calc
    _ = ∫ x, K x * f x + c * (K x * g x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change K x * (f x + c * g x) = K x * f x + c * (K x * g x)
      rw [mul_add, mul_left_comm (K x) c]
    _ = _ := by rw [integral_add (hmul hf) ((hmul hg).const_mul c), integral_const_mul]

public theorem literalFourier_add_const_mul_domain
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) (c : ℂ) :
    Integrable (fun x => f x + c * g x) ∧
      MemLp (fun x => f x + c * g x) 2 volume := by
  refine ⟨hf.add (hg.const_mul c), ?_⟩
  exact hf₂.add (hg₂.const_smul c)

end TuranConvex
