module

public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualTayUniformStrongRemainderOfClaim1
import TuranConvex.ManuscriptActualPolynomialFourierZeroProfile
import TuranConvex.ManuscriptLiteralNormalizedRadialProfileFinsetSum
import TuranConvex.ManuscriptLiteralRadialProfileUnitAddScaled
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators Nat

namespace TuranConvex

/-- The exact ordinary finite Taylor sum on the actual polynomial path is
the affine radial Fourier profile with coefficients δ₀+s qbar whenever the
positive factorial-normalized jets have their actual finite radial
representations. The uniform H remainder is then the genuine Claim 2,
not an additional assumed approximation or comparison rate. -/
public theorem manuscript_actual_tay_radial_profile_remainder_of_positive_jet_rows
    (d m k r : ℕ) (hd : 0<d)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ),
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j))
    (q : Fin k → sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ) :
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
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (B.indicator (fun _ : E => (1 : ℂ))) (t • e.val)
    let R := fun (a : Fin (r+1) → ℝ) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r a) (t • e.val)
    let qbar := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
      ∑ j : Fin k, s^j.val*q j θ l
    let qs := fun (s : ℝ) (θ : S) (l : Fin (r+1)) =>
      (if l=0 then 1 else 0)+s*qbar s θ l
    let A := fun (s : ℝ) (θ : S) (t : ℝ) => R (qs s θ) t
    let T := fun (s t : ℝ) (θ : S) =>
      ∑ j ∈ Finset.range (k+1),
        ((j ! : ℝ)⁻¹*s^j) • iteratedDeriv j (fun u : ℝ => ψ u t θ) 0
    (∀ (j : Fin k) (θ : S) (t : ℝ),
      (((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0 =
        R (q j θ) t) →
    (∀ θ : S, ∀ t : ℝ, ψ 0 t θ=Φ t) ∧
      (∀ s t : ℝ, ∀ θ : S, T s t θ=A s θ t) ∧
      ∃ δ C : ℝ, 0<δ ∧ 0≤C ∧
        ∀ s : ℝ, |s|<δ → ∀ θ : S,
          Integrable (fun ξ : E => ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2) μ ∧
          Real.sqrt ((b*κ)*∫ ξ : E, ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2 ∂μ)≤
            C*|s|^(k+1) := by
  classical
  intro E μ S B b κ e h K ψ Φ R qbar qs A T hJet
  have hBase (θ : S) (t : ℝ) : ψ 0 t θ=Φ t :=
    (manuscript_actual_polynomial_fourier_zero_profile d m P).2.2 e θ t
  have hT (s t : ℝ) (θ : S) : T s t θ=A s θ t := by
    let J := fun j : ℕ => ((j ! : ℝ)⁻¹*s^j) •
      iteratedDeriv j (fun u : ℝ => ψ u t θ) 0
    have hJ0 : J 0=Φ t := by
      simpa only [J,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one,
        one_smul,iteratedDeriv_zero] using hBase θ t
    have hJ (j : Fin k) : J (j.val+1) =
        (s:ℂ)*(Complex.ofReal (s^j.val)*R (q j θ) t) := by
      change (((j.val+1)! : ℝ)⁻¹*s^(j.val+1)) •
        iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0 = _
      calc
        _ = s^(j.val+1) •
            ((((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0) := by
          rw [smul_smul,mul_comm (s^(j.val+1)) (((j.val+1)! : ℝ)⁻¹)]
        _ = (s:ℂ)*(Complex.ofReal (s^j.val)*R (q j θ) t) := by
          rw [hJet j θ t,Complex.real_smul,pow_succ,Complex.ofReal_mul]
          ring
    have hR : R (qbar s θ) t =
        ∑ j : Fin k, Complex.ofReal (s^j.val)*R (q j θ) t :=
      manuscript_literal_normalized_radial_profile_finset_sum
        (d+1) r k (t • e.val) (fun j => s^j.val) (fun j => q j θ)
    have hAff : A s θ t=Φ t+(s:ℂ)*R (qbar s θ) t :=
      manuscript_literal_radial_profile_unit_add_scaled (d+1) r (qbar s θ) s e.val t
    calc
      T s t θ = ∑ j : Fin (k+1), J j.val := Finset.sum_range J
      _ = J 0+(∑ j : Fin k, J (j.val+1)) :=
        Fin.sum_univ_succ (fun j : Fin (k+1) => J j.val)
      _ = Φ t+∑ j : Fin k, (s:ℂ)*(Complex.ofReal (s^j.val)*R (q j θ) t) := by
        rw [hJ0]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => hJ j)
      _ = Φ t+(s:ℂ)*R (qbar s θ) t := by
        rw [hR,Finset.mul_sum]
      _ = A s θ t := hAff.symm
  refine ⟨hBase,hT,?_⟩
  obtain ⟨δ,hδ,C,hC,hBound⟩ :=
    manuscript_actual_tay_uniform_strong_remainder_of_claim1 d m k hd P he
  refine ⟨δ,C,hδ,hC,?_⟩
  intro s hs θ
  have hEq : (fun ξ : E => ‖ψ s ‖ξ‖ θ-T s ‖ξ‖ θ‖^2) =
      (fun ξ : E => ‖A s θ ‖ξ‖-ψ s ‖ξ‖ θ‖^2) := by
    funext ξ
    rw [hT s ‖ξ‖ θ,norm_sub_rev]
  rw [← hEq]
  exact hBound s hs θ

end TuranConvex
