module
public import TuranConvex.ManuscriptOwnedSpectralWitness
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.ManuscriptActualSuppliedRadialRepsLineSpectralComparison
import TuranConvex.ManuscriptSameUnitBallNormalizedDifference
import TuranConvex.ManuscriptFactorFreeDirectionalComparisonAbsorption
import TuranConvex.ManuscriptLiteralLineRealL1Gap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_owned_line_factor_free_comparison
    (d r : ℕ) (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (A ψ v : ℝ → ℂ) (hAr : ∀ t, (A t).im = 0) (hAe : Function.Even A)
    (q : Fin (r+1) → ℝ) (KJet Γ CC τ s : ℝ)
    (hKJet : 0 ≤ KJet) (hs : 0 ≤ s)
    (hτ : (2*CC*KJet)*τ ≤ (1 : ℝ)/8)
    (hsD : s*(1+KJet) ≤ (1 : ℝ)/8) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let cAng := fun j : ℕ => ∫ ω : sphere (0 : E) 1, (inner ℝ (e₀ : E) (ω : E))^(2*j) ∂σ
    let Dq := ∑ j : Fin (r+1), |(q j - if j = 0 then 1 else 0) / cAng j.val|
    Dq ≤ CC*τ →
    ManuscriptLeftSpectralWitness d (2*r) b KJet Γ A ψ v →
    ManuscriptRightSpectralWitness d b ψ v →
    let P := fun t : ℝ => ((b⁻¹ : ℝ) : ℂ) *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r q)
        (t • (e₀ : E))
    let z := Real.sqrt ((b*κ) * ∫ ξ : E, ((ψ ‖ξ‖).re-(P ‖ξ‖).re)^2)
    let W := (b*κ) * ∫ ξ : E, ((ψ ‖ξ‖).re)^2
    let Bv := (b*κ) * ∫ ξ : E, (v ‖ξ‖ * conj (P ‖ξ‖)).re
    let Q := (b*κ) * ∫ ξ : E, (A ‖ξ‖).re - ((ψ ‖ξ‖).re)^2
    let Gap := (b*κ) * ∫ ξ : E, |(A ‖ξ‖).re - ((ψ ‖ξ‖).re)^2|
    let R := Q - (2*Bv+s*Γ) + 4*z^2 + (s*(1+KJet))^2
    0 ≤ R ∧ Gap ≤ 4*Real.sqrt W*Real.sqrt R + 4*R := by
  intro E μ ν σ b κ cAng Dq hDq L T P z W Bv Q Gap R
  let g := L.factor
  let c := manuscript_scalar_negative_fourier g
  let a := manuscriptLineEvenFactor g
  let u := fun t => a t - ψ t
  let RR := manuscriptLineActualResidual g A ψ
  let η := manuscriptLineActualEta d b RR
  let Ua := L.representative.carrier
  let Uψ := T.psiRep.carrier
  let Uv := T.vRep.carrier
  let U := fun x => Ua x - Uψ x
  obtain ⟨hUS,hU₁,hU₂,_hUR,hUL,hUF⟩ :=
    manuscript_same_unit_ball_normalized_difference_representative Ua Uψ
      (fun ξ => a ‖ξ‖) (fun ξ => ψ ‖ξ‖) b L.representative.supported T.psiRep.supported
      L.representative.integrable T.psiRep.integrable L.representative.memLpTwo T.psiRep.memLpTwo
      L.representative.realValued T.psiRep.realValued L.representative.rotations T.psiRep.rotations
      L.representative.normalized T.psiRep.normalized
  have haE : Function.Even a := by
    intro t
    change (((c (-t)+c (-(-t)))/2 : ℂ).re : ℂ) = (((c t+c (-t))/2 : ℂ).re : ℂ)
    rw [neg_neg,add_comm (c (-t)) (c t)]
  have huE : Function.Even u := by
    intro t
    change a (-t)-ψ (-t) = a t-ψ t
    rw [haE,T.psiEven]
  have hc0 : c 0 = 1 := by
    change ∫ s : ℝ, g s * Complex.exp ((-(s*0) : ℝ) * Complex.I) = _
    simp only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    exact L.massOne
  have ha0 : a 0 = 1 := by
    change (((c 0+c (-0))/2 : ℂ).re : ℂ) = _
    simp only [neg_zero,hc0]
    norm_num
  have hu0 : u 0 = 0 := by change a 0-ψ 0 = 0; rw [ha0,T.psiZero,sub_self]
  have hSq (t : ℝ) : ‖c t‖^2 = (A t).re := by
    have Ht := congrArg Complex.re (L.factors t)
    change (A t).re = ((‖c t‖^2 : ℝ) : ℂ).re at Ht
    rw [Complex.ofReal_re] at Ht
    exact Ht.symm
  have hj (j : Fin (r+1)) : ‖iteratedDeriv (2*j.val) u 0 - iteratedDeriv (2*j.val) v 0‖ ≤
      KJet * η := L.matched (2*j.val) (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ j.isLt))
  have H := manuscript_actual_supplied_radial_reps_line_spectral_comparison d r e₀
    A c a ψ u v RR KJet (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hAr T.psiReal hSq hAe huE T.vEven hu0 T.vZero L.weighted hj
    U Uψ Uv hU₁ T.psiRep.integrable T.vRep.integrable hU₂ T.psiRep.memLpTwo T.vRep.memLpTwo
    hUS T.vRep.supported hUL T.vRep.rotations hUF T.psiRep.normalized T.vRep.normalized q
  have hη : 0 ≤ η := H.1
  have hQ : 2*Bv+(1-2*Dq*KJet)*η-2*z*Real.sqrt η ≤ Q := H.2.1
  have hGGap : Gap ≤ 2*Real.sqrt W*Real.sqrt η+η := H.2.2.2
  have hTax : 2*Dq*KJet*η ≤ (2*CC*KJet)*τ*η := by
    have hTaxBound := mul_le_mul_of_nonneg_right hDq
      (mul_nonneg (mul_nonneg zero_le_two hKJet) hη)
    nlinarith only [hTaxBound]
  have hΓ : Γ ≤ (1+KJet)*(Real.sqrt η+η) := by
    have hΓ' : Γ ≤ Real.sqrt η+KJet*η := L.gammaBound
    nlinarith only [hΓ',mul_nonneg hKJet (Real.sqrt_nonneg η),hη]
  have hLine : 2*Bv+(1-(2*CC*KJet)*τ)*η-2*z*Real.sqrt η ≤ Q := by
    nlinarith only [hQ,hTax]
  have hRes := manuscript_factor_free_directional_comparison_absorption
    Q Bv Γ η z 1 (2*CC*KJet) τ s (1+KJet) hη
      (by simpa only [mul_one] using hs) hτ (by simpa only [mul_one] using hsD) hΓ hLine
  rw [mul_one] at hRes
  have hR : η/4 ≤ R := by
    change η/4 ≤ Q-(2*Bv+s*Γ)+4*z^2+(s*(1+KJet))^2
    linarith only [hRes]
  refine ⟨(div_nonneg hη (by norm_num)).trans hR,?_⟩
  exact manuscript_factor_free_residual_controls_literal_L1_gap
    η R (Real.sqrt W) Gap hη (Real.sqrt_nonneg _) hR hGGap

end TuranConvex
