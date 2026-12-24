module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.LiteralFourierManuscriptBallPolynomialPair
import TuranConvex.ManuscriptActualBallSupportedEvenFourierJetRealMoment
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Metric
open scoped ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    (d r : ℕ) (hd : 0 < d) (q : Fin (r+1) → ℝ)
    (U : EuclideanSpace ℝ (Fin d) → ℂ)
    (hU : Integrable U) (hU₂ : MemLp U 2 volume) (hS : tsupport U ⊆ closedBall 0 1)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : ℝ → ℂ) (hzE : Function.Even z) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let c := fun j : ℕ => ∫ θ : sphere (0 : E) 1, (inner ℝ (e : E) (θ : E))^(2*j) ∂σ
    let P := fun t : ℝ => Complex.ofReal (b⁻¹) *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity d r q)
        (t • (e : E))
    (∀ ξ : E, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * z ‖ξ‖) →
    (b * ((2 * Real.pi)^d)⁻¹) * (∫ ξ : E, (z ‖ξ‖ * conj (P ‖ξ‖)).re) =
      ∑ j : Fin (r+1), (q j / c j.val) *
        ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) z 0).re) := by
  intro E μ b σ c P hz
  let F := compareShapeVariation_manuscriptLiteralFourier U
  let G := compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity d r q)
  have hb : b ≠ 0 := (ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne).ne'
  have he : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have hSx (ξ : E) : ((b⁻¹ : ℝ) : ℂ) * F ξ = z ‖ξ‖ := by
    change (((b⁻¹ : ℝ) : ℂ) * compareShapeVariation_manuscriptLiteralFourier U ξ) = _
    rw [hz ξ,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hb,Complex.ofReal_one,one_mul]
  have hPx (ξ : E) : ((b⁻¹ : ℝ) : ℂ) * G ξ = P ‖ξ‖ := by
    exact congrArg (fun x : ℂ => ((b⁻¹ : ℝ) : ℂ)*x)
      (manuscript_ball_polynomial_literal_Fourier_radial d r q (e : E) he ξ)
  have hTrace : (fun t : ℝ => F (t • (e : E))) = fun t => (b : ℂ)*z t := by
    funext t
    change compareShapeVariation_manuscriptLiteralFourier U (t • (e : E)) = (b : ℂ)*z t
    rw [hz, norm_smul,he,mul_one,Real.norm_eq_abs]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,hzE t]
  have hMoment (j : ℕ) : (∫ x : E, (inner ℝ x (e : E))^(2*j)*(U x).re) =
      b * ((-1 : ℝ)^j * (iteratedDeriv (2*j) z 0).re) := by
    let a : ℝ := (-1)^j
    let I := (∫ x : E, (inner ℝ x (e : E))^(2*j)*(U x).re)
    let J := (iteratedDeriv (2*j) z 0).re
    have H := manuscript_actual_ball_supported_even_Fourier_jet_real_moment U hU hS (e : E) j
    change (iteratedDeriv (2*j) (fun t : ℝ => F (t • (e : E))) 0).re = a * I at H
    rw [hTrace,iteratedDeriv_const_mul_field,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at H
    have ha : a*a = 1 := by
      change (-1 : ℝ)^j * (-1)^j = 1
      rw [← mul_pow]
      simp
    change I = b * (a * J)
    calc
      _ = a * (a * I) := by rw [← mul_assoc,ha,one_mul]
      _ = a * (b * J) := congrArg (fun t : ℝ => a*t) H.symm
      _ = _ := by ac_rfl
  have hInt : (∫ ξ : E, (((b⁻¹ : ℝ) : ℂ)*F ξ * conj (((b⁻¹ : ℝ) : ℂ)*G ξ)).re) =
      ∫ ξ : E, (z ‖ξ‖ * conj (P ‖ξ‖)).re := by
    apply integral_congr_ae
    exact ae_of_all μ fun ξ => by
      change (((b⁻¹ : ℝ) : ℂ)*F ξ * conj (((b⁻¹ : ℝ) : ℂ)*G ξ)).re =
        (z ‖ξ‖ * conj (P ‖ξ‖)).re
      rw [hSx ξ,hPx ξ]
  have hPair := manuscript_ballPolynomial_finite_spectral_pair d r hd q U hU hU₂ hS hRot e
  change (b * ((2 * Real.pi)^d)⁻¹) *
    (∫ ξ : E, (((b⁻¹ : ℝ) : ℂ)*F ξ * conj (((b⁻¹ : ℝ) : ℂ)*G ξ)).re) =
      b⁻¹ * ∑ j : Fin (r+1), (q j / c j.val) *
        (∫ x : E, (inner ℝ x (e : E))^(2*j.val)*(U x).re) at hPair
  rw [hInt] at hPair
  rw [hPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hMoment]
  let a : ℝ := q j / c j.val
  let J : ℝ := (-1)^j.val * (iteratedDeriv (2*j.val) z 0).re
  change b⁻¹ * (a * (b * J)) = a * J
  calc
    _ = (b⁻¹*b) * (a*J) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hb,one_mul]

end TuranConvex
