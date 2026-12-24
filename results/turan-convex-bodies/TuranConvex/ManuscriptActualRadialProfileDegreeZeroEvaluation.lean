module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.LiteralFourierManuscriptBallPolynomial
import TuranConvex.ManuscriptActualNormalizedRadialPolynomialPairingFiniteJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

public theorem manuscript_actual_radial_profile_degree_zero_evaluation
    {d : ℕ} (U : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hU : Integrable U) (hU₂ : MemLp U 2 volume) (hS : tsupport U ⊆ closedBall 0 1)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1)),
      (U ∘ L) =ᵐ[volume] U)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (z : ℝ → ℂ) (hzE : Function.Even z) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • (e : E))
    (∀ ξ : E, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * z ‖ξ‖) →
    (b*((2*Real.pi)^(d+1))⁻¹)*(∫ ξ : E, (z ‖ξ‖ * conj (Φ ‖ξ‖)).re ∂μ) = (z 0).re := by
  intro E μ B b Φ hFourier
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let S := sphere (0 : E) 1
  let κ := b*((2*Real.pi)^(d+1))⁻¹
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hσ : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]
  let q : Fin 1 → ℝ := fun _ => 1
  let P := fun t : ℝ => Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) 0 q)
      (t • (e : E))
  have hD : manuscriptBallPolynomialDensity (d+1) 0 q = B.indicator (fun _ : E => (1 : ℂ)) := by
    funext x
    change B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial q y)) x =
      B.indicator (fun _ : E => (1 : ℂ)) x
    apply congrArg (fun a : E → ℂ => B.indicator a x)
    funext y
    simp [manuscriptBallPolynomial,q]
  have hP (t : ℝ) : P t = Φ t := by
    change Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) 0 q)
        (t • (e : E)) = Φ t
    rw [hD]
  let c := fun j : ℕ => ∫ θ : S, (inner ℝ (e : E) (θ : E))^(2*j) ∂σ
  have hc : c 0 = 1 := by
    change (∫ θ : S, (inner ℝ (e : E) (θ : E))^(2*0) ∂σ) = 1
    simp only [Nat.mul_zero,pow_zero]
    rw [integral_const,measureReal_def,hσ,ENNReal.toReal_one,one_smul]
  have hpair := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    (d+1) 0 (Nat.succ_pos d) q U hU hU₂ hS hRot e z hzE hFourier
  change κ * (∫ ξ : E, (z ‖ξ‖ * conj (P ‖ξ‖)).re ∂μ) =
    ∑ j : Fin 1, (q j / c j.val) * ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) z 0).re) at hpair
  have hRight : (∑ j : Fin 1, (q j / c j.val) *
      ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) z 0).re)) = (z 0).re := by
    rw [Fin.sum_univ_one]
    change (1 / c 0) * ((-1 : ℝ)^0 * (iteratedDeriv 0 z 0).re) = (z 0).re
    simp only [hc,div_one,pow_zero,iteratedDeriv_zero,one_mul]
  change κ * (∫ ξ : E, (z ‖ξ‖ * conj (Φ ‖ξ‖)).re ∂μ) = (z 0).re
  simpa only [hP] using hpair.trans hRight

end TuranConvex
