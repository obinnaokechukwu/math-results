module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.ManuscriptActualPolynomialAllOrderGainAndCompetitiveDiscrepancy
import all TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import all TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import all TuranConvex.ManuscriptActualComplexAndRealTuranMasses
import all TuranConvex.ManuscriptComplexPDRealPart
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import all TuranConvex.ManuscriptRealTuranAdmissible

public section

namespace TuranPublished
open MeasureTheory Set Metric
open scoped ENNReal BigOperators Pointwise
public theorem manuscript_actual_polynomial_all_order_gain_and_competitive_discrepancy
    (d m k : ℕ) (hd : 0<d) (hk : 0<k)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j, ∀ z : Fin (d+1) → ℝ,
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    ∃ δ Cgain Cdist : ℝ, 0<δ ∧ 0≤Cgain ∧ 0≤Cdist ∧
      ∀ s : ℝ, |s|<δ →
        let T := manuscriptComplexTuranValue (K s)
        0≤T/(μ.real (K s))-1 ∧
          T/(μ.real (K s))-1≤Cgain*|s|^(2*(k+1)) ∧
          ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s)≤∫ x, f x →
            let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
            let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
              compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
            ((κ)*∫ ξ : E, ‖F ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ)≤
              Cdist*|s|^(k+1) := by
  exact TuranConvex.manuscript_actual_polynomial_all_order_gain_and_competitive_discrepancy d m k hd hk P he
end TuranPublished
