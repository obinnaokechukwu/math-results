module

public import TuranConvex.ManuscriptActualTayFiniteRadialProfileRemainder
public import TuranConvex.ManuscriptActualPolynomialAllOrderComparisonOfFiniteProfileRemainder

open MeasureTheory Set Metric
open scoped ENNReal BigOperators Pointwise

namespace TuranConvex

/-- Unconditional polynomial-path flatness and uniform competitive
Fourier discrepancy following the original finite Taylor argument.
For each fixed positive Taylor order k, the actual Claims 2 and 3
supply the finite degree, continuous angular coefficients and signed
H-remainder on this very support body. The literal comparison then
gives the rates simultaneously, uniformly over competitive real f.
No profile, approximation, gain or discrepancy estimate is assumed. -/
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
  intro E μ S κ h K
  obtain ⟨r,q,hUC,_hJet,_hTaylor,δT,Berr,hδT,hBerr,hRem⟩ :=
    manuscript_actual_tay_finite_radial_profile_remainder d m k hd P he
  have hq : ∀ j l, Continuous (fun θ => q j θ l) :=
    fun j l => (hUC j l).continuous
  exact manuscript_actual_polynomial_all_order_comparison_of_finite_profile_remainder
    d m k r hd hk P he q hq δT Berr hδT hBerr
    (fun s hs θ => (hRem s hs θ).2)

end TuranConvex
