module

public import TuranConvex.ManuscriptActualFinitePolynomialFourierBulkIteratedHasDerivAt
public import TuranConvex.ManuscriptActualTayLocalJetsJointContinuous
public import TuranConvex.ManuscriptTaySignedJetRemainderNorm
public import TuranConvex.ManuscriptTayDecayRemainderStrongEnergy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Metric MeasureTheory
open scoped BigOperators Nat

namespace TuranConvex

/-- Claim 2 for the actual literal normalized polynomial path.
The only unpaid quantitative input is the actual top derivative
decay on a signed local interval (Claim 1). Ordinary derivatives,
frequency measurability, squared integrability, and the uniform
weighted Taylor estimate are all derived. -/
public theorem manuscript_actual_tay_uniform_strong_remainder
    (d m k : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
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
    (∃ δ>0, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S, ∀ t : ℝ, 0≤t →
      ‖iteratedDeriv (k+1) (fun u : ℝ => ψ u t θ) s‖≤
        C*Real.sqrt (((1+t)^(d+2))⁻¹)) →
    ∃ δ>0, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S,
      Integrable (fun ξ : E => ‖ψ s ‖ξ‖ θ-T s ‖ξ‖ θ‖^2) μ ∧
        Real.sqrt (κ*∫ ξ : E, ‖ψ s ‖ξ‖ θ-T s ‖ξ‖ θ‖^2 ∂μ)≤C*|s|^(k+1) := by
  intro E S μ b κ h K ψ T hDecay
  obtain ⟨δA,hδA,C,hC,hA⟩ := hDecay
  obtain ⟨δD,hδD,hD⟩ := manuscript_actual_finite_polynomial_fourier_bulk_iterated_hasDerivAt d m P he
  obtain ⟨δJ,hδJ,hJ⟩ := manuscript_actual_tay_local_jets_joint_continuous d m P he
  let δ := min δA (min δD δJ)
  have hδ : 0<δ := lt_min hδA (lt_min hδD hδJ)
  have hδa : δ≤δA := min_le_left _ _
  have hδd : δ≤δD := (min_le_right _ _).trans (min_le_left _ _)
  have hδj : δ≤δJ := (min_le_right _ _).trans (min_le_right _ _)
  let C₀ := C/(k ! : ℝ)
  have hC₀ : 0≤C₀ := div_nonneg hC (Nat.cast_nonneg _)
  have hκ : 0≤κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  let D := C₀*Real.sqrt (κ*∫ ξ : E,((1+‖ξ‖)^(d+2))⁻¹ ∂μ)
  refine ⟨δ,hδ,D,mul_nonneg hC₀ (Real.sqrt_nonneg _),?_⟩
  intro s hs θ
  let R := fun t : ℝ => ψ s t θ-T s t θ
  have hψC : Continuous (fun t : ℝ => ψ s t θ) := by
    have H := (hJ 0 s (hs.trans_le hδj)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => θ)))
    change Continuous (fun t : ℝ => iteratedDeriv 0 (fun u : ℝ => ψ u t θ) s) at H
    simpa only [iteratedDeriv_zero] using H
  have hTC : Continuous (fun t : ℝ => T s t θ) := by
    change Continuous (fun t : ℝ =>
      ∑ j ∈ Finset.range (k+1),
        ((j ! : ℝ)⁻¹*s^j) • iteratedDeriv j (fun u : ℝ => ψ u t θ) 0)
    apply continuous_finsetSum
    intro j _
    have hjC := (hJ j 0 (by simpa using hδJ)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => θ)))
    change Continuous (fun t : ℝ => iteratedDeriv j (fun u : ℝ => ψ u t θ) 0) at hjC
    exact (continuous_const : Continuous (fun _ : ℝ => ((j ! : ℝ)⁻¹ * s^j))).smul hjC
  have hR : Measurable R := (hψC.sub hTC).measurable
  have hRB (t : ℝ) (ht : 0≤t) :
      ‖R t‖≤C₀*|s|^(k+1)*Real.sqrt (((1+t)^(d+2))⁻¹) := by
    let Ct := C*Real.sqrt (((1+t)^(d+2))⁻¹)
    have hCt : 0≤Ct := mul_nonneg hC (Real.sqrt_nonneg _)
    have H := manuscript_tay_signed_jet_remainder_norm
      (fun u : ℝ => ψ u t θ) δ Ct k hδ hCt
      (fun j u hu => hD j u (hu.trans_le hδd) θ t)
      (fun u hu => hA u (hu.trans_le hδa) θ t ht) s hs
    exact H.trans_eq (by dsimp [Ct,C₀]; ring)
  exact manuscript_tay_decay_remainder_strong_energy d k κ C₀ s hκ hC₀ R hR hRB

end TuranConvex
