module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_unit_real_square_l1_cosine_bound
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (u v : E → ℝ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hu1 : (∫ x, (u x)^2 ∂μ) = 1) (hv1 : (∫ x, (v x)^2 ∂μ) = 1) :
    (∫ x, |(u x)^2-(v x)^2| ∂μ) ≤
      2 * Real.sqrt (1 - (∫ x, u x*v x ∂μ)^2) := by
  let W := fun x => u x-v x
  let Z := fun x => u x+v x
  let J := ∫ x, u x*v x ∂μ
  have hW : MemLp W 2 μ := hu.sub hv
  have hZ : MemLp Z 2 μ := hu.add hv
  have iU : Integrable (fun x => (u x)^2) μ := by
    have eU : (fun x => (u x)^2) = u*u := by
      funext x
      change u x ^ 2 = u x * u x
      exact pow_two _
    rw [eU]
    exact hu.integrable_mul hu
  have iV : Integrable (fun x => (v x)^2) μ := by
    have eV : (fun x => (v x)^2) = v*v := by
      funext x
      change v x ^ 2 = v x * v x
      exact pow_two _
    rw [eV]
    exact hv.integrable_mul hv
  have iUV : Integrable (fun x => u x*v x) μ := hu.integrable_mul hv
  have hAdds : (∫ x, (u x)^2+(v x)^2 ∂μ) = 2 := by
    have H : (∫ x, (u x)^2+(v x)^2 ∂μ) = (∫ x, (u x)^2 ∂μ) + ∫ x, (v x)^2 ∂μ :=
      integral_add iU iV
    rw [H,hu1,hv1]
    norm_num
  have hScale : (∫ x, 2*(u x*v x) ∂μ) = 2*J := integral_const_mul _ _
  have hW₂ : (∫ x, (W x)^2 ∂μ) = 2-2*J := by
    have H : (fun x => (W x)^2) = fun x => ((u x)^2+(v x)^2)-2*(u x*v x) := by
      funext x
      dsimp [W]
      ring
    have H' : (∫ x, ((u x)^2+(v x)^2)-2*(u x*v x) ∂μ) =
        (∫ x, (u x)^2+(v x)^2 ∂μ) - ∫ x, 2*(u x*v x) ∂μ :=
      integral_sub (iU.add iV) (iUV.const_mul 2)
    rw [H,H',hAdds,hScale]
  have hZ₂ : (∫ x, (Z x)^2 ∂μ) = 2+2*J := by
    have H : (fun x => (Z x)^2) = fun x => ((u x)^2+(v x)^2)+2*(u x*v x) := by
      funext x
      dsimp [Z]
      ring
    have H' : (∫ x, ((u x)^2+(v x)^2)+2*(u x*v x) ∂μ) =
        (∫ x, (u x)^2+(v x)^2 ∂μ) + ∫ x, 2*(u x*v x) ∂μ :=
      integral_add (iU.add iV) (iUV.const_mul 2)
    rw [H,H',hAdds,hScale]
  have hEq : (∫ x, |(u x)^2-(v x)^2| ∂μ) = ∫ x, ‖W x‖*‖Z x‖ ∂μ := by
    apply integral_congr_ae
    exact ae_of_all μ fun x => by
      change |u x ^ 2 - v x ^ 2| = ‖W x‖ * ‖Z x‖
      rw [Real.norm_eq_abs,Real.norm_eq_abs,← abs_mul]
      congr 1
      dsimp [W,Z]
      ring
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hWM : MemLp (fun x => ‖W x‖) (ENNReal.ofReal (2 : ℝ)) μ := by rw [hTwo]; exact hW.norm
  have hZM : MemLp (fun x => ‖Z x‖) (ENNReal.ofReal (2 : ℝ)) μ := by rw [hTwo]; exact hZ.norm
  have hCS : (∫ x, ‖W x‖ * ‖Z x‖ ∂μ) ≤
      Real.sqrt (∫ x, (W x)^2 ∂μ)*Real.sqrt (∫ x, (Z x)^2 ∂μ) := by
    simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using
      (integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (ae_of_all μ (fun x => norm_nonneg (W x))) (ae_of_all μ (fun x => norm_nonneg (Z x)))
        hWM hZM)
  have hW0 : 0 ≤ 2-2*J := hW₂ ▸ integral_nonneg (fun x => sq_nonneg (W x))
  calc
    _ = ∫ x, ‖W x‖*‖Z x‖ ∂μ := hEq
    _ ≤ _ := hCS
    _ = _ := by
      rw [hW₂,hZ₂,← Real.sqrt_mul hW0,show (2-2*J)*(2+2*J) = 4*(1-J^2) by ring,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]

end TuranConvex
