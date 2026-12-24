module
public import TuranConvex.ManuscriptPwsLpTwoFixedSet
public import TuranConvex.ManuscriptPwsInverseMultiplierL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_pws_inverse_zero_on_fixed_set_from_literal_integrals
    {d : ℕ}
    (U : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hrep : ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ), Integrable g →
      ∀ (hg : MemLp g 2 volume), U.symm (hg.toLp g) =ᵐ[volume]
        (fun x => (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
          ∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * g ξ))
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (r : ℕ → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : StronglyMeasurable f) (hf₂ : MemLp f 2 volume)
    (hr : ∀ n, StronglyMeasurable (r n)) (hb : ∀ n x, ‖r n x‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 1))
    (hfr₁ : ∀ n, Integrable (fun x => r n x * f x))
    (hfr₂ : ∀ n, MemLp (fun x => r n x * f x) 2 volume)
    (hvanish : ∀ᶠ n in atTop, ∀ x ∈ S,
      (∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * (r n ξ * f ξ)) = 0) :
    U.symm (hf₂.toLp f) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict S]
      (fun _ => 0) := by
  let u := U.symm (hf₂.toLp f)
  let v n := U.symm ((hfr₂ n).toLp (fun x => r n x * f x))
  have hz : ∀ᶠ n in atTop, v n =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict S]
      (fun _ => 0) := by
    filter_upwards [hvanish] with n hn
    have hrn := (hrep _ (hfr₁ n) (hfr₂ n)).restrict (s := S)
    apply hrn.trans
    apply (ae_restrict_iff' hS).mpr
    exact ae_of_all _ fun x hx => by
      change (↑((Real.sqrt ((2*Real.pi)^d))⁻¹) : ℂ) *
        (∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * (r n ξ * f ξ)) = 0
      rw [hn x hx, mul_zero]
  exact manuscript_Lp2_limit_zero_on_eventually_zero_set S u v hz
    (manuscript_inverse_isometry_multiplier_L2_limit U f r hf hf₂ hr hb ht hfr₂)

end TuranConvex
