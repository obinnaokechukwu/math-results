module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierParseval
public import TuranConvex.LiteralFourierLinearity
public import TuranConvex.LiteralFourierIntegratedPolarization
public import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem literalFourier_cross_parseval
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    Integrable (fun x => f x * conj (g x)) ∧
    Integrable (fun ξ => compareShapeVariation_manuscriptLiteralFourier f ξ *
      conj (compareShapeVariation_manuscriptLiteralFourier g ξ)) ∧
    (∫ x, f x * conj (g x)) =
      Complex.ofReal (((2 * Real.pi)^d)⁻¹) *
        ∫ ξ, compareShapeVariation_manuscriptLiteralFourier f ξ *
          conj (compareShapeVariation_manuscriptLiteralFourier g ξ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := compareShapeVariation_manuscriptLiteralFourier f
  let G := compareShapeVariation_manuscriptLiteralFourier g
  let K : ℝ := ((2 * Real.pi)^d)⁻¹
  let Q (u : E → ℂ) : ℝ := ∫ x, ‖u x‖^2
  have hF := compareShapeVariation_manuscriptLiteralFourier_parseval f hf hf₂
  have hG := compareShapeVariation_manuscriptLiteralFourier_parseval g hg hg₂
  have hfc : Continuous F := (compareShapeVariation_literalFourier_continuous_bounded f hf).1
  have hgc : Continuous G := (compareShapeVariation_literalFourier_continuous_bounded g hg).1
  have hcomb (c : ℂ) :
      Integrable (fun x => ‖f x + c * g x‖^2) ∧
      Integrable (fun ξ => ‖F ξ + c * G ξ‖^2) ∧
      Q (fun x => f x + c * g x) = K * Q (fun ξ => F ξ + c * G ξ) := by
    obtain ⟨h₁, h₂⟩ := literalFourier_add_const_mul_domain f g hf hg hf₂ hg₂ c
    have heq : compareShapeVariation_manuscriptLiteralFourier (fun x => f x + c * g x) =
        fun ξ => F ξ + c * G ξ :=
      funext (literalFourier_add_const_mul f g hf hg c)
    obtain ⟨hi, hh⟩ := compareShapeVariation_manuscriptLiteralFourier_parseval _ h₁ h₂
    rw [heq] at hi hh
    exact ⟨h₂.integrable_norm_pow (by decide), hi, hh⟩
  have rp := hcomb 1
  have rm := hcomb (-1)
  have ip := hcomb Complex.I
  have im := hcomb (-Complex.I)
  simp only [one_mul] at rp
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at rm
  simp only [neg_mul, ← sub_eq_add_neg] at im
  obtain ⟨hs, hsr, hsi⟩ := literalFourier_integrated_polarization f g
    hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hf₂.integrable_norm_pow (by decide)) (hg₂.integrable_norm_pow (by decide))
    rp.1 rm.1 ip.1 im.1
  obtain ⟨ht, htr, hti⟩ := literalFourier_integrated_polarization F G
    hfc.aestronglyMeasurable hgc.aestronglyMeasurable hF.1 hG.1
    rp.2.1 rm.2.1 ip.2.1 im.2.1
  let A : ℂ := ∫ x, f x * conj (g x)
  let B : ℂ := ∫ x, F x * conj (G x)
  have hr : 4 * A.re = K * (4 * B.re) := by
    change Q (fun x => f x + g x) - Q (fun x => f x - g x) = 4 * A.re at hsr
    change Q (fun x => F x + G x) - Q (fun x => F x - G x) = 4 * B.re at htr
    rw [← hsr, rp.2.2, rm.2.2, ← mul_sub, htr]
  have hi : 4 * A.im = K * (4 * B.im) := by
    change Q (fun x => f x + Complex.I * g x) -
      Q (fun x => f x - Complex.I * g x) = 4 * A.im at hsi
    change Q (fun x => F x + Complex.I * G x) -
      Q (fun x => F x - Complex.I * G x) = 4 * B.im at hti
    rw [← hsi, ip.2.2, im.2.2, ← mul_sub, hti]
  refine ⟨hs, ht, ?_⟩
  change A = Complex.ofReal K * B
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ = (1 / 4 : ℝ) * (4 * A.re) := by ring
      _ = _ := by rw [hr]; ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    calc
      _ = (1 / 4 : ℝ) * (4 * A.im) := by ring
      _ = _ := by rw [hi]; ring

end TuranConvex
