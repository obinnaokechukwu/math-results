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

public theorem manuscript_literal_line_real_L1_gap_from_L2_residual
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (F ψ u R : E → ℝ)
    (hψ : MemLp ψ 2 μ) (hu : MemLp u 2 μ) (hR : Integrable R μ)
    (hRu : ∀ x, (u x)^2 ≤ R x) (hF : ∀ x, F x-(ψ x)^2 = 2*ψ x*u x+R x)
    (scale : ℝ) (hScale0 : 0 ≤ scale) :
    let η := scale * ∫ x, R x ∂μ
    let zψ := Real.sqrt (scale * ∫ x, (ψ x)^2 ∂μ)
    Integrable (fun x => |F x-(ψ x)^2|) μ ∧
      scale * ∫ x, |F x-(ψ x)^2| ∂μ ≤ 2*zψ*Real.sqrt η+η := by
  intro η zψ
  have iRaw : Integrable (fun x => ψ x*u x) μ := hψ.integrable_mul hu
  have iDec : Integrable (fun x => 2*(ψ x*u x)+R x) μ := (iRaw.const_mul 2).add hR
  have iF : Integrable (fun x => F x-(ψ x)^2) μ :=
    iDec.congr (ae_of_all μ fun x => ((hF x).trans (by rw [mul_assoc])).symm)
  have iAbs : Integrable (fun x => |F x-(ψ x)^2|) μ := iF.abs
  have hDom (x : E) : |F x-(ψ x)^2| ≤ 2*|ψ x*u x|+R x := by
    rw [hF x,mul_assoc]
    calc
      _ ≤ |2*(ψ x*u x)|+|R x| := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_of_nonneg zero_le_two,abs_of_nonneg ((sq_nonneg _).trans (hRu x))]
  have hInt := integral_mono iAbs ((iRaw.abs.const_mul 2).add hR) hDom
  change (∫ x, |F x-(ψ x)^2| ∂μ) ≤ ∫ x, 2*|ψ x*u x|+R x ∂μ at hInt
  rw [integral_add (iRaw.abs.const_mul 2) hR,integral_const_mul] at hInt
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hψM : MemLp (fun x => ‖ψ x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    rw [h2]
    exact hψ.norm
  have huM : MemLp (fun x => ‖u x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    rw [h2]
    exact hu.norm
  have hCS : (∫ x, |ψ x*u x| ∂μ) ≤
      Real.sqrt (∫ x, (ψ x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ) := by
    simpa only [abs_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (ae_of_all μ (fun x => norm_nonneg (ψ x)))
        (ae_of_all μ (fun x => norm_nonneg (u x))) hψM huM)
  have iU2 : Integrable (fun x => (u x)^2) μ := by
    simpa only [pow_two] using
      (show Integrable (fun x => u x*u x) μ from hu.integrable_mul hu)
  have hUR : scale * ∫ x, (u x)^2 ∂μ ≤ η :=
    mul_le_mul_of_nonneg_left (integral_mono iU2 hR hRu) hScale0
  have hCSscaled : scale * (∫ x, |ψ x*u x| ∂μ) ≤ zψ*Real.sqrt η := by
    calc
      _ ≤ scale * (Real.sqrt (∫ x, (ψ x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hCS hScale0
      _ = zψ * Real.sqrt (scale * ∫ x, (u x)^2 ∂μ) := by
        change _ = Real.sqrt (scale * ∫ x, (ψ x)^2 ∂μ)*_
        simp only [Real.sqrt_mul hScale0]
        calc
          _ = (Real.sqrt scale * Real.sqrt scale) *
              (Real.sqrt (∫ x, (ψ x)^2 ∂μ) * Real.sqrt (∫ x, (u x)^2 ∂μ)) := by
            rw [Real.mul_self_sqrt hScale0]
          _ = _ := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUR) (Real.sqrt_nonneg _)
  refine ⟨iAbs,?_⟩
  have H := mul_le_mul_of_nonneg_left hInt hScale0
  change _ ≤ 2*zψ*Real.sqrt η+scale*(∫ x, R x ∂μ)
  nlinarith only [H,hCSscaled]

public theorem manuscript_factor_free_residual_controls_literal_L1_gap
    (η residual zψ gap : ℝ) (_hη : 0 ≤ η) (hz : 0 ≤ zψ)
    (hR : η/4 ≤ residual) (hGap : gap ≤ 2*zψ*Real.sqrt η+η) :
    gap ≤ 4*zψ*Real.sqrt residual+4*residual := by
  have hηR : η ≤ 4*residual := by linarith only [hR]
  have hRoot : Real.sqrt η ≤ 2*Real.sqrt residual := by
    have H := Real.sqrt_le_sqrt hηR
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at H
  have h := mul_le_mul_of_nonneg_left hRoot (mul_nonneg zero_le_two hz)
  nlinarith only [hGap,hηR,h]

end TuranConvex
