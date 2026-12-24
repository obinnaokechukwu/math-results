module
public import TuranConvex.ManuscriptActualRadialJacobiBallFamily
public import TuranConvex.ManuscriptActualRadialProfileGramNorm
import TuranConvex.ManuscriptActualRadialFiniteCoeffMoment

open MeasureTheory Set Metric
open scoped BigOperators
namespace TuranConvex

/-- One and the same actual radial polynomial family provides both the
zero-mean row coefficients and the exact Fourier Gram norm. No second
choice of coefficients, proxy norm, or spherical slice is used. -/
public theorem manuscript_actual_radial_centre_family
    (d r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let lam : ℝ := (d+1:ℝ)/2
    ∃ C : Fin (r+1)→Fin (r+1)→ℝ,
      (∀ j, (∑ k,C j k)=1) ∧
      (∀ j k : Fin (r+1), j<k → C j k=0) ∧
      (∀ j:Fin (r+1), 0<j.val →
        (∑ k:Fin (r+1),C j k*(lam/(lam+(k.val:ℝ))))=0) ∧
      (∀ (a : Fin (r+1)→ℝ) (v:E), ‖v‖=1 →
        let q := fun k:Fin (r+1) => ∑ j:Fin (r+1),a j*C j k
        let Q := manuscriptBallPolynomialDensity (d+1) r q
        let P := fun t:ℝ => Complex.ofReal b⁻¹ *
          compareShapeVariation_manuscriptLiteralFourier Q (t • v)
        (b*((2*Real.pi)^(d+1))⁻¹)*(∫ ξ:E,‖P ‖ξ‖‖^2 ∂μ) =
          ∑ j:Fin (r+1),(a j)^2*(lam/(lam+2*(j.val:ℝ)))) := by
  intro E μ B b lam
  obtain ⟨C,hSum,hZero,hMom,hNorm,hOrth⟩ :=
    manuscript_actual_radial_jacobi_ball_family d r
  refine ⟨C,hSum,hZero,?_,?_⟩
  · intro j hj
    have h := manuscript_actual_radial_finite_coeff_moment d r 0 (C j)
    have hzero := hMom j 0 hj
    rw [h] at hzero
    simpa only [Nat.add_zero] using hzero
  · intro a v hv
    exact manuscript_actual_radial_profile_gram_norm d r C a
      (fun j=>lam/(lam+2*(j.val:ℝ))) v hv hNorm hOrth

end TuranConvex
