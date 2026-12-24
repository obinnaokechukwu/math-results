module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def manuscriptLiteralModulate
    {d : ℕ} (η : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp ((↑(inner ℝ x η) : ℂ) * Complex.I) * f x

public theorem manuscriptLiteralFourier_modulate
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_manuscriptLiteralFourier (manuscriptLiteralModulate η f) ξ =
      compareShapeVariation_manuscriptLiteralFourier f (ξ - η) := by
  unfold compareShapeVariation_manuscriptLiteralFourier
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I) *
      (Complex.exp ((↑(inner ℝ x η) : ℂ) * Complex.I) * f x) =
    Complex.exp ((↑(-inner ℝ x (ξ - η)) : ℂ) * Complex.I) * f x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right]
  simp only [Complex.ofReal_neg, Complex.ofReal_sub]
  ring

public theorem manuscriptLiteralModulate_domain
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (η : EuclideanSpace ℝ (Fin d)) (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    Integrable (manuscriptLiteralModulate η f) ∧
      MemLp (manuscriptLiteralModulate η f) 2 volume := by
  let K (x : EuclideanSpace ℝ (Fin d)) :=
    Complex.exp ((↑(inner ℝ x η) : ℂ) * Complex.I)
  have hK : Continuous K := by
    dsimp only [K]
    fun_prop
  have hmeas : AEStronglyMeasurable (manuscriptLiteralModulate η f) volume :=
    hK.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hz : ∀ᵐ x ∂volume, ‖manuscriptLiteralModulate η f x‖ ≤ ‖f x‖ := by
    refine ae_of_all _ fun x => ?_
    rw [manuscriptLiteralModulate, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ⟨hf.norm.mono' hmeas hz, hf₂.norm.mono' hmeas hz⟩

end TuranConvex
