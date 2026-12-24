module
public import TuranConvex.ManuscriptActualRadialPolynomialPairingDifferenceZeroMassBound
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.ManuscriptSameFactorPointwiseSpectralComparison
import TuranConvex.ManuscriptActualSameFactorResidualRealMass
import TuranConvex.ManuscriptRadialWeightedEnergyTransfer
import TuranConvex.ManuscriptActualScaledLiteralFourierRealMemLp
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal Pointwise ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_supplied_radial_reps_line_spectral_comparison
    (d r : ℕ) (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (A c a ψ u v R : ℝ → ℂ) (KJet : ℝ)
    (ha : ∀ t, a t = (((c t+c (-t))/2 : ℂ).re : ℂ))
    (hu : ∀ t, u t = a t - ψ t)
    (hR : ∀ t, R t = A t - (a t)^2 + (u t)^2)
    (hA : ∀ t, (A t).im = 0) (hψR : ∀ t, (ψ t).im = 0)
    (hSq : ∀ t, ‖c t‖^2 = (A t).re) (hAE : Function.Even A)
    (huE : Function.Even u) (hvE : Function.Even v) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hRLine : Integrable (fun t : ℝ => |t|^d * ‖R t‖)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let η := (b*κ) * (((↑(d+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖)
    (∀ j : Fin (r+1), ‖iteratedDeriv (2*j.val) u 0 - iteratedDeriv (2*j.val) v 0‖ ≤ KJet*η) →
    ∀ U Uψ Uv : E → ℂ,
      Integrable U μ → Integrable Uψ μ → Integrable Uv μ →
      MemLp U 2 μ → MemLp Uψ 2 μ → MemLp Uv 2 μ →
      tsupport U ⊆ closedBall (0 : E) 1 →
      tsupport Uv ⊆ closedBall (0 : E) 1 →
      (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[μ] U) →
      (∀ L : E ≃ₗᵢ[ℝ] E, (Uv ∘ L) =ᵐ[μ] Uv) →
      (∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ)*u ‖ξ‖) →
      (∀ ξ, compareShapeVariation_manuscriptLiteralFourier Uψ ξ = (b : ℂ)*ψ ‖ξ‖) →
      (∀ ξ, compareShapeVariation_manuscriptLiteralFourier Uv ξ = (b : ℂ)*v ‖ξ‖) →
      ∀ q : Fin (r+1) → ℝ,
        let cAng := fun j : ℕ =>
          ∫ ω : sphere (0 : E) 1, (inner ℝ (e₀ : E) (ω : E))^(2*j) ∂σ
        let P := fun t : ℝ => ((b⁻¹ : ℝ) : ℂ) *
          compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r q)
            (t • (e₀ : E))
        let L := fun z : ℝ → ℂ =>
          (b * κ) * (∫ ξ : E, (z ‖ξ‖ * conj (P ‖ξ‖)).re)
        let Dq := ∑ j : Fin (r+1), |(q j - if j = 0 then 1 else 0) / cAng j.val|
        let z := Real.sqrt ((b * κ) * ∫ ξ : E, ((ψ ‖ξ‖).re - (P ‖ξ‖).re)^2)
        let qF := (b * κ) * ∫ ξ : E, (A ‖ξ‖).re - ((ψ ‖ξ‖).re)^2
        let Wψ := (b*κ) * ∫ ξ : E, ((ψ ‖ξ‖).re)^2
        let G := fun ξ : E => |(A ‖ξ‖).re - ((ψ ‖ξ‖).re)^2|
        0 ≤ η ∧ 2*L v + (1-2*Dq*KJet)*η - 2*z*Real.sqrt η ≤ qF ∧
          Integrable G μ ∧ (b*κ) * (∫ ξ : E, G ξ) ≤ 2*Real.sqrt Wψ*Real.sqrt η + η := by
  intro E μ ν σ b κ η hj U Uψ Uv hD₁ hUψ₁ hUv₁ hD₂ hUψ₂ hUv₂ hDS hUvS hDL hUvL hDF hUψF hUvF q
  have hDimA : Module.finrank ℝ E = d+1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1)
  have hb0 : b ≠ 0 := (ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne).ne'
  let cAng := fun j : ℕ => ∫ ω : sphere (0 : E) 1, (inner ℝ (e₀ : E) (ω : E))^(2*j) ∂σ
  let Q := manuscriptBallPolynomialDensity (d+1) r q
  let P := fun t : ℝ => ((b⁻¹ : ℝ) : ℂ) *
    compareShapeVariation_manuscriptLiteralFourier Q (t • (e₀ : E))
  let L := fun z : ℝ → ℂ => (b * κ) * (∫ ξ : E, (z ‖ξ‖ * conj (P ‖ξ‖)).re)
  let Dq := ∑ j : Fin (r+1), |(q j - if j = 0 then 1 else 0) / cAng j.val|
  have hPair : |L u - L v| ≤ Dq * (KJet * η) :=
    manuscript_actual_radial_polynomial_pairing_difference_zero_mass_bound
      (d+1) r (Nat.succ_pos d) q U Uv hD₁ hUv₁ hD₂ hUv₂
        hDS hUvS hDL hUvL e₀ u v huE hvE hu0 hv0 (KJet*η) hj hDF hUvF
  have huR (t : ℝ) : (u t).im = 0 := by
    rw [hu t,ha t,Complex.sub_im,Complex.ofReal_im,hψR t,sub_zero]
  have hReal (t : ℝ) :
      (u t).re^2 ≤ (R t).re ∧ ‖R t‖ = (R t).re ∧
      (A t).re-(ψ t).re^2 = 2*(ψ t).re*(u t).re+(R t).re := by
    rw [hR t,hu t,ha t]
    exact manuscript_actual_same_factor_residual_real_mass (c t) (c (-t)) (A t) (ψ t)
      (hA t) (hψR t) (hSq t) ((hSq (-t)).trans (congrArg Complex.re (hAE t)))
  obtain ⟨hRI,hRM⟩ := manuscript_radial_weighted_energy_transfer μ d hDimA (fun t => ‖R t‖) hRLine
  have hRir : Integrable (fun ξ : E => (R ‖ξ‖).re) μ :=
    hRI.congr (ae_of_all μ (fun ξ => (hReal ‖ξ‖).2.1))
  have hEta : (b*κ) * ∫ ξ : E, (R ‖ξ‖).re ∂μ = η := by
    change (b*κ) * ∫ ξ : E, (R ‖ξ‖).re ∂μ =
      (b*κ) * (((↑(d+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖)
    have HE : (∫ ξ : E, (R ‖ξ‖).re ∂μ) = ∫ ξ : E, ‖R ‖ξ‖‖ ∂μ :=
      integral_congr_ae (ae_of_all μ (fun ξ => (hReal ‖ξ‖).2.1.symm))
    rw [HE,hRM]
  have hMem (X : E → ℂ) (w : ℝ → ℂ) (hX₁ : Integrable X μ) (hX₂ : MemLp X 2 μ)
      (hX : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier X ξ = (b : ℂ)*w ‖ξ‖) :
      MemLp (fun ξ : E => (w ‖ξ‖).re) 2 μ := by
    apply manuscript_actual_scaled_literal_Fourier_real_memLp X hX₁ hX₂
      ((b⁻¹ : ℝ) : ℂ) (fun ξ : E => w ‖ξ‖)
    intro ξ
    rw [hX ξ,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hb0,Complex.ofReal_one,one_mul]
  have hLP : MemLp (fun ξ : E => (P ‖ξ‖).re) 2 μ := by
    have hQ₂ := manuscriptBallPolynomialDensity_memLp (d+1) r q 2
    have hQ₁ := memLp_one_iff_integrable.mp (manuscriptBallPolynomialDensity_memLp (d+1) r q 1)
    apply manuscript_actual_scaled_literal_Fourier_real_memLp Q hQ₁ hQ₂
      ((b⁻¹ : ℝ) : ℂ) (fun ξ : E => P ‖ξ‖)
    intro ξ
    exact congrArg (fun z : ℂ => ((b⁻¹ : ℝ) : ℂ) * z)
      (manuscript_ball_polynomial_literal_Fourier_radial (d+1) r q (e₀ : E)
        (mem_sphere_zero_iff_norm.mp e₀.property) ξ)
  have hscale : 0 ≤ b*κ :=
    mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hPairU : (b*κ) * (∫ ξ : E, (P ‖ξ‖).re*(u ‖ξ‖).re) = L u := by
    apply congrArg (fun x : ℝ => (b*κ)*x)
    apply integral_congr_ae
    exact ae_of_all μ fun ξ => by
      change (P ‖ξ‖).re*(u ‖ξ‖).re = (u ‖ξ‖ * conj (P ‖ξ‖)).re
      have H (x y : ℂ) (hx : x.im = 0) : y.re*x.re = (x*conj y).re := by
        rw [Complex.mul_re,Complex.conj_re,hx,zero_mul,sub_zero,mul_comm]
      exact H (u ‖ξ‖) (P ‖ξ‖) (huR _)
  have hPair' : |(b*κ)*(∫ ξ : E, (P ‖ξ‖).re*(u ‖ξ‖).re)-L v| ≤
      Dq * (KJet * η) := by
    rw [hPairU]
    exact hPair
  exact manuscript_same_factor_pointwise_spectral_comparison μ
    (fun ξ : E => (A ‖ξ‖).re) (fun ξ : E => (ψ ‖ξ‖).re) (fun ξ : E => (P ‖ξ‖).re)
    (fun ξ : E => (u ‖ξ‖).re) (fun ξ : E => (R ‖ξ‖).re)
    (hMem Uψ ψ hUψ₁ hUψ₂ hUψF) hLP (hMem U u hD₁ hD₂ hDF) hRir
    (fun ξ => (hReal ‖ξ‖).1) (fun ξ => (hReal ‖ξ‖).2.2)
    (b*κ) hscale η Dq KJet (L v) hEta hPair'

end TuranConvex
