module

public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualTayNormalizedPositiveJetRows
import TuranConvex.ManuscriptActualTayRadialProfileRemainderOfPositiveJetRows

open MeasureTheory Set Metric
open scoped BigOperators Nat

namespace TuranConvex

public theorem manuscript_actual_tay_finite_radial_profile_remainder
    (d m k : ℕ) (hd : 0<d)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ),
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let B := closedBall (0:E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    let T := fun (s t : ℝ) (θ : S) =>
      ∑ j ∈ Finset.range (k+1),
        ((j ! : ℝ)⁻¹*s^j) • iteratedDeriv j (fun u : ℝ => ψ u t θ) 0
    ∃ r : ℕ, ∃ q : Fin k → S → Fin (r+1) → ℝ,
      (∀ j l, UniformContinuous (fun θ => q j θ l)) ∧
      (∀ (j : Fin k) (θ : S) (t : ℝ),
        (((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0 =
          Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
            (manuscriptBallPolynomialDensity (d+1) r (q j θ)) (t • e.val)) ∧
      let qbar := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
        ∑ j : Fin k, s^j.val*q j θ l
      let qs := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
        (if l=0 then 1 else 0)+s*qbar s θ l
      let A := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (qs s θ)) (t • e.val)
      (∀ s t : ℝ, ∀ θ : S, T s t θ=A s θ t) ∧
      ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧
        ∀ s : ℝ, |s|<δ → ∀ θ : S,
          Integrable (fun ξ : E => ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2) μ ∧
          Real.sqrt ((b*κ)*∫ ξ : E, ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2 ∂μ)≤
            C*|s|^(k+1) := by
  classical
  intro E μ S B b κ e h K ψ T
  obtain ⟨r,q,hUC,hJet⟩ := manuscript_actual_tay_normalized_positive_jet_rows d m k hd P he
  let qbar := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
    ∑ j : Fin k, s^j.val*q j θ l
  let qs := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
    (if l=0 then 1 else 0)+s*qbar s θ l
  let A := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity (d+1) r (qs s θ)) (t • e.val)
  have hTail : (∀ s t : ℝ, ∀ θ : S, T s t θ=A s θ t) ∧
      ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧
        ∀ s : ℝ, |s|<δ → ∀ θ : S,
          Integrable (fun ξ : E => ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2) μ ∧
          Real.sqrt ((b*κ)*∫ ξ : E, ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2 ∂μ)≤
            C*|s|^(k+1) :=
    (manuscript_actual_tay_radial_profile_remainder_of_positive_jet_rows
      d m k r hd P he q hJet).2
  exact ⟨r,q,hUC,hJet,hTail⟩

end TuranConvex
