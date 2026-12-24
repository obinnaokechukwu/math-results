module
public import TuranConvex.ManuscriptLiteralFourierInversePositiveActual
import TuranConvex.ManuscriptPwsFixedHalfspaceInverse

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_pws_actual_inverse_zero_on_fixed_oriented_halfspace
    {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) (a : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (r : ℕ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : StronglyMeasurable f) (hf₂ : MemLp f 2 volume)
    (hr : ∀ n, StronglyMeasurable (r n)) (hb : ∀ n x, ‖r n x‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 1))
    (hfr₁ : ∀ n, Integrable (fun x => r n x * f x))
    (hfr₂ : ∀ n, MemLp (fun x => r n x * f x) 2 volume)
    (hvanish : ∀ᶠ n in atTop, ∀ x ∈ {x | a < inner ℝ e x},
      (∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * (r n ξ * f ξ)) = 0) :
    (manuscript_literalFourier_actual_Lp2_equiv d).symm (hf₂.toLp f) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | a < inner ℝ e x}]
      (fun _ => 0) :=
  manuscript_pws_inverse_zero_on_fixed_set_from_literal_integrals
    (manuscript_literalFourier_actual_Lp2_equiv d)
    (@manuscript_literalFourier_actual_Lp2_inverse_rep d)
    {x | a < inner ℝ e x}
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
    f r hf hf₂ hr hb ht hfr₁ hfr₂ hvanish

end TuranConvex
