module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Metric Set

namespace TuranConvex

/-- Exact radial power moment on the closed unit ball, including n=0.
The ambient dimension is d+1, so the denominator is always positive. -/
public theorem manuscript_unit_ball_norm_pow_integral (d n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    (∫ x in B, ‖x‖^n ∂μ) = (d+1 : ℝ) * b / (d+1+n : ℝ) := by
  intro E μ B b
  let f := (Iic (1 : ℝ)).indicator (fun r : ℝ => r^n)
  have hD : Module.finrank ℝ E = d+1 := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1)
  have hD' : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun k : ℕ => k-1) hD).trans (Nat.add_sub_cancel d 1)
  have hLeft : (∫ x in B, ‖x‖^n ∂μ) = ∫ x : E, f ‖x‖ ∂μ := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change B.indicator (fun y : E => ‖y‖^n) x = f ‖x‖
    by_cases hx : x ∈ B
    · have h : ‖x‖ ∈ Iic (1 : ℝ) := mem_closedBall_zero_iff.mp hx
      rw [indicator_of_mem hx,show f ‖x‖ = ‖x‖^n from indicator_of_mem h _]
    · have h : ‖x‖ ∉ Iic (1 : ℝ) := fun h => hx (mem_closedBall_zero_iff.mpr h)
      rw [indicator_of_notMem hx,show f ‖x‖ = 0 from indicator_of_notMem h _]
  have hRight : (∫ r in Ioi (0 : ℝ), r^d * f r) = 1 / (d+1+n : ℝ) := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), (Iic (1 : ℝ)).indicator (fun t : ℝ => t^(d+n)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r _
        change r^d * f r = (Iic (1 : ℝ)).indicator (fun t : ℝ => t^(d+n)) r
        by_cases hr : r ∈ Iic (1 : ℝ)
        · rw [show f r = r^n from indicator_of_mem hr _, indicator_of_mem hr,pow_add]
        · rw [show f r = 0 from indicator_of_notMem hr _, indicator_of_notMem hr,mul_zero]
      _ = ∫ r in Ioc (0 : ℝ) 1, r^(d+n) := by
        rw [setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
        simp only [one_pow,zero_pow (Nat.succ_ne_zero (d+n)),sub_zero,Nat.cast_add]
        rw [add_right_comm (d : ℝ) (n : ℝ) 1]
  have H := integral_fun_norm_addHaar μ f
  rw [hD',hD,← μ.addHaar_real_closedBall_eq_addHaar_real_ball] at H
  have hMain : (∫ x : E, f ‖x‖ ∂μ) = ((d+1 : ℕ) : ℝ) * b *
      ∫ r in Ioi (0 : ℝ), r^d * f r := by
    simpa only [b,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul,mul_assoc] using H
  rw [hLeft,hMain,hRight,Nat.cast_add,Nat.cast_one,mul_one_div]

end TuranConvex
