module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_scalar_interval_negative_phase_norm_bounds
    (a b t : ℝ) (hab : a ≤ b) :
    let J := ∫ x in Icc a b, Complex.exp ((-(x*t) : ℝ) * Complex.I)
    ‖J‖ ≤ b-a ∧ (t ≠ 0 → ‖J‖ ≤ 2 / |t|) := by
  intro J
  have hexp (v : ℝ) : ‖Complex.exp ((v : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I v
  refine ⟨?_, ?_⟩
  · have H := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
      (s := Icc a b) (C := (1 : ℝ)) (f := fun x => Complex.exp ((-(x*t) : ℝ) * Complex.I))
      measure_Icc_lt_top (fun x _ => (hexp (-(x*t))).le)
    simpa only [one_mul, Real.volume_real_Icc_of_le hab] using H
  · intro ht
    let c : ℂ := (↑(-t) : ℂ) * Complex.I
    have hc : c ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht)) Complex.I_ne_zero
    have hphase : (fun x : ℝ => Complex.exp ((-(x*t) : ℝ) * Complex.I)) =
        (fun x : ℝ => Complex.exp (c * (x : ℂ))) := by
      funext x
      congr 1
      unfold c
      simp only [Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    have hj : J = (Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))) / c := by
      change (∫ x in Icc a b, (fun x : ℝ => Complex.exp ((-(x*t) : ℝ) * Complex.I)) x) = _
      rw [hphase, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      exact integral_exp_mul_complex hc
    have hC : ‖c‖ = |t| := by
      unfold c
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have hb (x : ℝ) : ‖Complex.exp (c * (x : ℂ))‖ = 1 :=
      (congrArg (fun z : ℂ => ‖z‖) (congrFun hphase x)).symm.trans (hexp (-(x*t)))
    rw [hj, Complex.norm_div, hC]
    apply div_le_div_of_nonneg_right _ (abs_nonneg t)
    calc
      ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖ ≤
          ‖Complex.exp (c * (b : ℂ))‖ + ‖Complex.exp (c * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hb b, hb a]; norm_num

end TuranConvex
