module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_integrate_factor_free_sqrt_residual
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (L W R : X → ℝ)
    (hL : Integrable L μ) (hW : Integrable W μ) (hR : Integrable R μ)
    (hW0 : ∀ᵐ x ∂μ, 0 ≤ W x) (hR0 : ∀ᵐ x ∂μ, 0 ≤ R x)
    (hBound : ∀ᵐ x ∂μ, L x ≤ 4 * Real.sqrt (W x) * Real.sqrt (R x) + 4 * R x) :
    (∫ x, L x ∂μ) ≤
      4 * (Real.sqrt (∫ x, W x ∂μ) * Real.sqrt (∫ x, R x ∂μ)) + 4 * ∫ x, R x ∂μ := by
  let f := fun x => Real.sqrt (W x)
  let g := fun x => Real.sqrt (R x)
  have hf0 : ∀ᵐ x ∂μ, 0 ≤ f x := ae_of_all μ (fun _ => Real.sqrt_nonneg _)
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ g x := ae_of_all μ (fun _ => Real.sqrt_nonneg _)
  have hf2 : (fun x => f x ^ 2) =ᵐ[μ] W := hW0.mono (fun _ hx => Real.sq_sqrt hx)
  have hg2 : (fun x => g x ^ 2) =ᵐ[μ] R := hR0.mono (fun _ hx => Real.sq_sqrt hx)
  have hfM : AEStronglyMeasurable f μ := hW.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have hgM : AEStronglyMeasurable g μ := hR.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
  have memSq (v : X → ℝ) (hMv : AEStronglyMeasurable v μ)
      (hV0 : ∀ x, 0 ≤ v x) (hV2 : Integrable (fun x => v x ^ 2) μ) : MemLp v 2 μ := by
    apply (memLp_norm_rpow_iff (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
      hMv two_ne_zero ENNReal.ofNat_ne_top).1
    rw [div_eq_mul_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rw [memLp_one_iff_integrable]
    refine hV2.congr (ae_of_all μ fun x => ?_)
    change v x ^ 2 = ‖v x‖ ^ (2 : ℝ≥0∞).toReal
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (hV0 x)]
  have hf : MemLp f 2 μ := memSq f hfM (fun _ => Real.sqrt_nonneg _) (hW.congr hf2.symm)
  have hg : MemLp g 2 μ := memSq g hgM (fun _ => Real.sqrt_nonneg _) (hR.congr hg2.symm)
  have hfg : Integrable (fun x => f x * g x) μ := by
    have H : Integrable (fun x => W x + R x) μ := hW.add hR
    refine H.mono' (hfM.mul hgM) ?_
    filter_upwards [hf0,hg0,hf2,hg2] with x hfx hgx hfx2 hgx2
    rw [Real.norm_of_nonneg (mul_nonneg hfx hgx)]
    change (f x)^2 = W x at hfx2
    change (g x)^2 = R x at hgx2
    nlinarith only [sq_nonneg (f x-g x),hfx2,hgx2,mul_nonneg hfx hgx]
  have hOther : Integrable (fun x => 4 * (f x * g x) + 4 * R x) μ :=
    (hfg.const_mul 4).add (hR.const_mul 4)
  have hFirst : (∫ x, L x ∂μ) ≤ ∫ x, 4*(f x*g x)+4*R x ∂μ := by
    refine integral_mono_ae hL hOther ?_
    filter_upwards [hBound] with x hx
    simpa only [mul_assoc] using hx
  have hConj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by rw [h2]; exact hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by rw [h2]; exact hg
  have hHol := integral_mul_le_Lp_mul_Lq_of_nonneg hConj hf0 hg0 hf' hg'
  have hCS : (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, W x ∂μ) * Real.sqrt (∫ x, R x ∂μ) := by
    rw [← integral_congr_ae hf2, ← integral_congr_ae hg2]
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hHol
  rw [integral_add (hfg.const_mul 4) (hR.const_mul 4)] at hFirst
  simp only [integral_const_mul] at hFirst
  have hfour : (0 : ℝ) ≤ 4 := by norm_num
  exact hFirst.trans (add_le_add (mul_le_mul_of_nonneg_left hCS hfour) (le_refl _))

end TuranConvex
