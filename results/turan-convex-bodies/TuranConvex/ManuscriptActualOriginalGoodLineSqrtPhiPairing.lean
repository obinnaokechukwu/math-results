module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalEvenFactorExport
import TuranConvex.ManuscriptActualEvenLineCarrierTraceEqualsLiteralEvenFactor
import TuranConvex.ManuscriptActualRadialProfileDegreeZeroEvaluation
import TuranConvex.ManuscriptActualEvenFactorResidualEnergy
import TuranConvex.ManuscriptLiteralSqrtProfilePairingLower
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptLpTwoFromNormSquare
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_original_good_line_sqrt_phi_pairing
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (e e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (hPos : 0 < sSup ((fun y => inner ℝ e.val y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f) (hfI : Integrable f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K)
    (hF0 : compareShapeVariation_manuscriptLiteralFourier f 0 = 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let h := sSup ((fun y => inner ℝ e.val y) '' K)
    let F := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e.val)
    let W := fun t : ℝ => (F t).re
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • e₀.val)
    (∀ t, (F t).im = 0) → (∀ t, 0 ≤ W t) → Function.Even W →
    IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) →
    MemLp (fun ξ : E => Φ ‖ξ‖) 2 μ →
    1 ≤ (b*κ) * ∫ ξ : E, Real.sqrt (W ‖ξ‖) * ‖Φ ‖ξ‖‖ ∂μ := by
  intro E μ B b κ h F W Φ hFR hWN hWE hWeight hΦ
  obtain ⟨g,hgS,hgI,_hg₂,hg0,hFactor,U,hUS,hUI,hU₂,_hUR,hRot,hUhat⟩ :=
    manuscript_actual_original_even_factor_export K hK hSym e.val
      (mem_sphere_zero_iff_norm.mp e.property) hPos f hf hComp hSupp hF0 hFR hWN hWE hWeight
  let c := manuscript_scalar_negative_fourier g
  let a := fun t : ℝ => ((c t+c (-t))/2).re
  let z := fun t : ℝ => (a t : ℂ)
  have hc0 : c 0 = 1 := by
    change (∫ s : ℝ, g s * Complex.exp ((↑(-(s*0) : ℝ) : ℂ) * Complex.I)) = 1
    simpa only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using hg0
  have ha0 : a 0 = 1 := by
    change ((c 0+c (-0))/2).re = 1
    rw [neg_zero,hc0,show ((1+1 : ℂ)/2) = 1 by norm_num,Complex.one_re]
  have hzE : Function.Even z := by
    intro t
    change (((c (-t) + c (-(-t)))/2).re : ℂ) = (((c t+c (-t))/2).re : ℂ)
    rw [neg_neg,add_comm (c (-t)) (c t)]
  have hzU (ξ : E) : compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ)*z ‖ξ‖ := by
    have HT := manuscript_actual_even_line_carrier_trace_equals_literal_even_factor (d+1) g hgI hgS ξ
    change _ = (b : ℂ)*(((c ‖ξ‖+c (-‖ξ‖))/2).re : ℂ)
    exact (hUhat ξ).trans (congrArg (fun w : ℂ => (b : ℂ)*(w.re : ℂ)) HT)
  have hA (t : ℝ) : (a t)^2 ≤ W t := by
    have hC (w : ℝ) : ‖c w‖^2 = W w := by
      have H := congrArg Complex.re (hFactor w)
      exact (H.trans (Complex.ofReal_re _)).symm
    have H := (manuscript_actual_even_factor_residual_energy_majorizes_discrepancy
      (c t) (c (-t)) (W t) 0 (hC t) ((hC (-t)).trans (hWE t))).2
    change (a t-0)^2 ≤ W t-(a t)^2+(a t-0)^2 at H
    linarith only [H]
  have haM : AEStronglyMeasurable (fun ξ : E => a ‖ξ‖) μ := by
    have hUcont := (compareShapeVariation_literalFourier_continuous_bounded U hUI).1
    have hb : 0 < b := ENNReal.toReal_pos
      (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
      ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
    have HE (ξ : E) : b⁻¹*(compareShapeVariation_manuscriptLiteralFourier U ξ).re = a ‖ξ‖ := by
      rw [hzU ξ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      change b⁻¹*(b*(a ‖ξ‖ : ℂ).re) = _
      rw [Complex.ofReal_re,← mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
    exact ((continuous_const.mul (Complex.continuous_re.comp hUcont)).aestronglyMeasurable).congr
      (ae_of_all μ HE)
  have hWC : Continuous W :=
    Complex.continuous_re.comp ((compareShapeVariation_literalFourier_continuous_bounded f hfI).1.comp
      ((continuous_id.div_const h).smul continuous_const))
  have hWR : Integrable (fun ξ : E => W ‖ξ‖) μ := by
    apply (integrable_fun_norm_addHaar μ).2
    rw [finrank_euclideanSpace_fin,Nat.add_sub_cancel]
    simpa only [smul_eq_mul] using hWeight
  have hM : MemLp (fun ξ : E => Real.sqrt (W ‖ξ‖)) 2 μ := by
    refine manuscript_memLp_two_of_integrable_norm_sq _
      ((Real.continuous_sqrt.comp (hWC.comp continuous_norm)).aestronglyMeasurable) ?_
    refine hWR.congr (ae_of_all μ fun ξ => ?_)
    change W ‖ξ‖ = ‖Real.sqrt (W ‖ξ‖)‖^2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hWN ‖ξ‖)]
  have hb₀ : 0 ≤ b*κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hEval := manuscript_actual_radial_profile_degree_zero_evaluation U hUI hU₂ hUS hRot
    e₀ z hzE hzU
  have hEval' : (b*κ)*∫ ξ : E, ((a ‖ξ‖ : ℂ)*conj (Φ ‖ξ‖)).re ∂μ = 1 := by
    simpa only [z,Complex.ofReal_re,ha0] using hEval
  have hDom := (manuscript_literal_sqrt_profile_pairing_lower μ
    (fun ξ : E => W ‖ξ‖) (fun ξ : E => a ‖ξ‖) (fun ξ : E => Φ ‖ξ‖)
    hM hΦ haM (fun ξ => hA ‖ξ‖) (b*κ) hb₀).2.2
  exact hEval'.ge.trans hDom

end TuranConvex
