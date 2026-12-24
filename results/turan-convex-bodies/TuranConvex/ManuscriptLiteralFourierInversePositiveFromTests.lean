module
public import TuranConvex.ManuscriptLpTwoInverseDenseUnique
public import TuranConvex.ManuscriptLiteralFourierInversePair

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_inverse_positive_from_real_tests
    {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hq : MemLp (fun x => (c : ℂ) *
      conj (compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ)) x)) 2 volume)
    (ht : ∀ (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))), Integrable g →
      (∫ x, u x * conj (g x)).re =
        (∫ x, ((c : ℂ) * conj (compareShapeVariation_manuscriptLiteralFourier
          (fun ξ => conj (f ξ)) x)) * conj (g x)).re) :
    u =ᵐ[volume] (fun x => (c : ℂ) *
      ∫ ξ, Complex.exp ((↑(inner ℝ ξ x) : ℂ) * Complex.I) * f ξ) := by
  let q := fun x => (c : ℂ) *
    conj (compareShapeVariation_manuscriptLiteralFourier (fun ξ => conj (f ξ)) x)
  have hq' : MemLp q 2 volume := hq
  have hqAE : hq'.toLp q =ᵐ[volume] q := hq'.coeFn_toLp
  have he : u = hq'.toLp q :=
    manuscript_Lp2_eq_of_integrable_real_pair_eq _ _ fun g hg => by
      have H : (∫ x, (hq'.toLp q) x * conj (g x)) = ∫ x, q x * conj (g x) := by
        apply integral_congr_ae
        filter_upwards [hqAE] with x hx
        exact congrArg (fun z : ℂ => z * conj (g x)) hx
      exact (ht g hg).trans (congrArg Complex.re H).symm
  have hAE : u =ᵐ[volume] q := by
    rw [he]
    exact hqAE
  exact hAE.trans (ae_of_all _ fun x => congrArg ((c : ℂ) * ·)
    (manuscript_literalFourier_conj_positive_phase f x))

end TuranConvex
