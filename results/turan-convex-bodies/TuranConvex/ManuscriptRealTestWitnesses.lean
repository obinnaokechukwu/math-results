module
public import TuranConvex.ManuscriptModulatedRealProfile

open MeasureTheory

namespace TuranConvex

public theorem manuscript_real_tests_from_literal_modulations
    {d : ℕ} (W : ℕ → EuclideanSpace ℝ (Fin d) → ℂ)
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (hDomain : ∀ n η, Integrable (manuscriptLiteralModulate η (W n)) ∧
      MemLp (manuscriptLiteralModulate η (W n)) 2 volume)
    (hForward : ∀ n x, compareShapeVariation_manuscriptLiteralFourier (W n) x =
      ((c * K n x : ℝ) : ℂ)) :
    ∀ n η, ∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable g ∧ MemLp g 2 volume ∧
      ∀ y, compareShapeVariation_manuscriptLiteralFourier g y =
        ((c * K n (y - η) : ℝ) : ℂ) :=
  fun n η => ⟨manuscriptLiteralModulate η (W n),
    (hDomain n η).1, (hDomain n η).2,
    manuscript_modulated_real_profile (W n) (K n) c (hForward n) η⟩

end TuranConvex
