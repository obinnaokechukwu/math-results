module
public import TuranConvex.ManuscriptLiteralFourierInversePair

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_normalized_inverse_pair
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hg : Integrable g) (c : ℝ) :
    (∫ ξ, f ξ * conj ((c : ℂ) * compareShapeVariation_manuscriptLiteralFourier g ξ)) =
      ∫ x, ((c : ℂ) * conj (compareShapeVariation_manuscriptLiteralFourier
        (fun ξ => conj (f ξ)) x)) * conj (g x) := by
  let Fg := compareShapeVariation_manuscriptLiteralFourier g
  let Ff := compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ))
  have hl : (∫ ξ, f ξ * conj ((c : ℂ) * Fg ξ)) =
      ∫ ξ, (c : ℂ) * (f ξ * conj (Fg ξ)) := by
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      change f ξ * conj ((c : ℂ) * Fg ξ) = (c : ℂ) * (f ξ * conj (Fg ξ))
      rw [map_mul, Complex.conj_ofReal, mul_left_comm]
  have hr : (∫ x, ((c : ℂ) * conj (Ff x)) * conj (g x)) =
      ∫ x, (c : ℂ) * (conj (Ff x) * conj (g x)) := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ((c : ℂ) * conj (Ff x)) * conj (g x) =
        (c : ℂ) * (conj (Ff x) * conj (g x))
      exact mul_assoc _ _ _
  change (∫ ξ, f ξ * conj ((c : ℂ) * Fg ξ)) = ∫ x, ((c : ℂ) * conj (Ff x)) * conj (g x)
  rw [hl, hr, integral_const_mul, integral_const_mul]
  exact congrArg ((c : ℂ) * ·) (manuscript_literalFourier_inverse_pair f g hf hg)

end TuranConvex
