module
public import TuranConvex.ManuscriptLpTwoIsometryPairRe
public import TuranConvex.ManuscriptLiteralFourierNormalizedInversePair

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_inverse_real_test_pair
    {d : ℕ}
    (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (c : ℝ)
    (hT : ∀ (g : EuclideanSpace ℝ (Fin d) → ℂ), Integrable g →
      ∀ (hg : MemLp g 2 volume), T (hg.toLp g) =ᵐ[volume]
        (fun x => (c : ℂ) * compareShapeVariation_manuscriptLiteralFourier g x))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : Integrable f) (hfp : MemLp f 2 volume)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (hu : T u = hfp.toLp f)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (hg : Integrable g) :
    (∫ x, u x * conj (g x)).re =
      (∫ x, ((c : ℂ) * conj (compareShapeVariation_manuscriptLiteralFourier
        (fun ξ => conj (f ξ)) x)) * conj (g x)).re := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgp : MemLp (fun x : E => g x) 2 volume := Lp.memLp g
  have hgLp : hgp.toLp (fun x : E => g x) = g := Lp.toLp_coeFn g hgp
  have hTg : T g =ᵐ[volume]
      (fun ξ => (c : ℂ) * compareShapeVariation_manuscriptLiteralFourier (fun x : E => g x) ξ) := by
    have H := hT (fun x : E => g x) hg hgp
    rwa [hgLp] at H
  have hTu : T u =ᵐ[volume] f := by
    rw [hu]
    exact hfp.coeFn_toLp
  calc
    _ = (∫ x, T u x * conj (T g x)).re :=
      (manuscript_Lp2_isometry_pair_re T u g).symm
    _ = (∫ ξ, f ξ * conj ((c : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier (fun x : E => g x) ξ)).re := by
      apply congrArg Complex.re
      apply integral_congr_ae
      filter_upwards [hTu, hTg] with x hx hy
      change T u x = f x at hx
      change T g x = (c : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier (fun y : E => g y) x at hy
      change T u x * conj (T g x) = f x * conj ((c : ℂ) *
        compareShapeVariation_manuscriptLiteralFourier (fun y : E => g y) x)
      rw [hx, hy]
    _ = _ := congrArg Complex.re
      (manuscript_literal_normalized_inverse_pair f (fun x : E => g x) hf hg c)

end TuranConvex
