module

public import TuranConvex.ManuscriptActualFinitePolynomialFourierClaim1
public import TuranConvex.ManuscriptActualTayUniformStrongRemainder
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
open scoped BigOperators Nat

namespace TuranConvex

/-- Actual low and high frequency estimates meet on t=1.
The literal weighted dyadic envelope differs by only the fixed
factor sqrt(2^(d+2)), uniformly in all t≥0. -/
public theorem manuscript_tay_low_high_to_sqrt_envelope
    (d : ℕ) (C t B : ℝ) (hC : 0≤C) (ht : 0≤t)
    (hLow : t≤1 → B≤C)
    (hHigh : 1≤t → B≤C/(t*(Real.sqrt t)^d)) :
    B≤(C*Real.sqrt ((2:ℝ)^(d+2)))*Real.sqrt (((1+t)^(d+2))⁻¹) := by
  let A := Real.sqrt ((2:ℝ)^(d+2))
  let D := Real.sqrt ((1+t)^(d+2))
  have hA : 0≤A := Real.sqrt_nonneg _
  have hD : 0<D := Real.sqrt_pos.2 (pow_pos (by positivity) _)
  rw [Real.sqrt_inv]
  change B≤(C*A)*D⁻¹
  rw [← div_eq_mul_inv]
  by_cases h : t≤1
  · have hbase : 1+t≤2 := by linarith only [h]
    have hDA : D≤A := Real.sqrt_le_sqrt
      (pow_le_pow_left₀ (by positivity) hbase _)
    apply (hLow h).trans
    exact (le_div_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hDA hC)
  · have h1 : 1≤t := le_of_lt (lt_of_not_ge h)
    have htp : 0<t := lt_of_lt_of_le zero_lt_one h1
    let Q := t*(Real.sqrt t)^d
    have hQ : 0<Q := mul_pos htp (pow_pos (Real.sqrt_pos.2 htp) _)
    have hQsq : Q^2=t^(d+2) := by
      dsimp [Q]
      rw [mul_pow,← pow_mul, Nat.mul_comm d 2, pow_mul,Real.sq_sqrt ht,
        pow_add, mul_comm]
    have hAsq : A^2=(2:ℝ)^(d+2) := Real.sq_sqrt (by positivity)
    have hBase : 1+t≤2*t := by linarith only [h1]
    have hDA : D≤A*Q := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg hA hQ.le,?_⟩
      rw [mul_pow,hAsq,hQsq,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hBase _
    apply (hHigh h1).trans
    change C/Q≤C*A/D
    apply (div_le_div_iff₀ hQ hD).mpr
    calc
      C*D≤C*(A*Q) := mul_le_mul_of_nonneg_left hDA hC
      _=(C*A)*Q := by ring

/-- The actual original Claim 2 with the derivative decay
premise discharged by the verified original Claim 1. -/
public theorem manuscript_actual_tay_uniform_strong_remainder_of_claim1
    (d m k : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let b := μ.real (closedBall (0:E) 1)
    let κ := b*((2*Real.pi)^(d+1))⁻¹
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
    ∃ δ>0, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S,
      Integrable (fun ξ : E => ‖ψ s ‖ξ‖ θ-T s ‖ξ‖ θ‖^2) μ ∧
        Real.sqrt (κ*∫ ξ : E, ‖ψ s ‖ξ‖ θ-T s ‖ξ‖ θ‖^2 ∂μ)≤C*|s|^(k+1) := by
  intro E S μ b κ h K ψ T
  obtain ⟨δ,hδ,hC⟩ := manuscript_actual_finite_polynomial_fourier_claim1 d m hd P he
  obtain ⟨C,hC0,hB⟩ := hC (k+1)
  apply manuscript_actual_tay_uniform_strong_remainder d m k P he
  refine ⟨δ,hδ,C*Real.sqrt ((2:ℝ)^(d+2)),mul_nonneg hC0 (Real.sqrt_nonneg _),?_⟩
  intro s hs θ t ht
  have hBound := hB s hs θ t
  exact manuscript_tay_low_high_to_sqrt_envelope d C t _ hC0 ht
    (fun hLow => hBound.1 (by simpa only [abs_of_nonneg ht] using hLow))
    (fun hHigh => by
      have hh := hBound.2 (by simpa only [abs_of_nonneg ht] using hHigh)
      simpa only [abs_of_nonneg ht] using hh)

end TuranConvex
