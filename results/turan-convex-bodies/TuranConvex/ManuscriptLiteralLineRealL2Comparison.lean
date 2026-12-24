module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_literal_line_real_L2_comparison
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (F ψ P u R : E → ℝ)
    (hψ : MemLp ψ 2 μ) (hP : MemLp P 2 μ) (hu : MemLp u 2 μ) (hR : Integrable R μ)
    (hRu : ∀ x, (u x)^2 ≤ R x) (hF : ∀ x, F x-(ψ x)^2 = 2*ψ x*u x+R x)
    (scale : ℝ) (hScale0 : 0 ≤ scale) :
    let η := scale * ∫ x, R x ∂μ
    let zs := scale * ∫ x, (ψ x-P x)^2 ∂μ
    0 ≤ η ∧
      2*(scale * ∫ x, P x*u x ∂μ) + η - 2*Real.sqrt zs*Real.sqrt η ≤
        scale * ∫ x, F x-(ψ x)^2 ∂μ := by
  intro η zs
  let D := fun x => ψ x-P x
  have hD : MemLp D 2 μ := hψ.sub hP
  have iPu : Integrable (fun x => P x*u x) μ := hP.integrable_mul hu
  have iDu : Integrable (fun x => D x*u x) μ := hD.integrable_mul hu
  have iψu : Integrable (fun x => ψ x*u x) μ := hψ.integrable_mul hu
  have iU2 : Integrable (fun x => (u x)^2) μ := by
    simpa only [pow_two] using
      (show Integrable (fun x => u x*u x) μ from hu.integrable_mul hu)
  have hR0 : 0 ≤ ∫ x, R x ∂μ :=
    integral_nonneg (fun x => (sq_nonneg _).trans (hRu x))
  have hη0 : 0 ≤ η := mul_nonneg hScale0 hR0
  have hU : scale * ∫ x, (u x)^2 ∂μ ≤ η :=
    mul_le_mul_of_nonneg_left (integral_mono iU2 hR hRu) hScale0
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hDm : MemLp (fun x => ‖D x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    rw [h2]
    exact hD.norm
  have hUm : MemLp (fun x => ‖u x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    rw [h2]
    exact hu.norm
  have hCauchy := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all μ (fun x => norm_nonneg (D x)))
    (ae_of_all μ (fun x => norm_nonneg (u x)))
    hDm hUm
  have hCS0 : |∫ x, D x*u x ∂μ| ≤
      Real.sqrt (∫ x, (D x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ) := by
    calc
      _ ≤ ∫ x, |D x*u x| ∂μ := abs_integral_le_integral_abs
      _ ≤ _ := by
        simpa only [abs_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hCauchy
  have hScale : scale * |∫ x, D x*u x ∂μ| ≤ Real.sqrt zs * Real.sqrt η := by
    calc
      _ ≤ scale * (Real.sqrt (∫ x, (D x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hCS0 hScale0
      _ = Real.sqrt zs * Real.sqrt (scale * ∫ x, (u x)^2 ∂μ) := by
        change _ = Real.sqrt (scale * ∫ x, (D x)^2 ∂μ) * _
        simp only [Real.sqrt_mul hScale0]
        calc
          _ = (Real.sqrt scale * Real.sqrt scale) *
              (Real.sqrt (∫ x, (D x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ)) := by
            rw [Real.mul_self_sqrt hScale0]
          _ = _ := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _)
  have hSplit : (∫ x, ψ x*u x ∂μ) = (∫ x, P x*u x ∂μ) + ∫ x, D x*u x ∂μ := by
    calc
      _ = ∫ x, P x*u x + D x*u x ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ (fun x => by
          change ψ x*u x = P x*u x + (ψ x-P x)*u x
          ring)
      _ = _ := integral_add iPu iDu
  have hId : (∫ x, F x-(ψ x)^2 ∂μ) = 2*(∫ x, ψ x*u x ∂μ) + ∫ x, R x ∂μ := by
    calc
      _ = ∫ x, 2*(ψ x*u x)+R x ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ (fun x => by
          change F x-(ψ x)^2 = 2*(ψ x*u x)+R x
          rw [hF x,mul_assoc])
      _ = _ := by rw [integral_add (iψu.const_mul 2) hR,integral_const_mul]
  have hNeg : -(Real.sqrt zs * Real.sqrt η) ≤ scale * ∫ x, D x*u x ∂μ := by
    have H := mul_le_mul_of_nonneg_left (neg_abs_le (∫ x, D x*u x ∂μ)) hScale0
    rw [mul_neg] at H
    exact (neg_le_neg hScale).trans H
  refine ⟨hη0,?_⟩
  rw [hId,hSplit]
  change 2*(scale * ∫ x, P x*u x ∂μ) + (scale * ∫ x, R x ∂μ) -
      2*Real.sqrt zs*Real.sqrt η ≤
      scale * (2*((∫ x, P x*u x ∂μ)+(∫ x, D x*u x ∂μ)) + ∫ x, R x ∂μ)
  nlinarith only [hNeg]

end TuranConvex
