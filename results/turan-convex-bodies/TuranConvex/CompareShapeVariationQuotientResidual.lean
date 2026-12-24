module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

namespace TuranConvex

theorem compareShapeVariation_quotientResidual
    (a b e t c : ℝ) (ht : 0 ≤ t) (hc : (1 : ℝ)/2 ≤ c)
    (hc1 : c ≤ 1) (hsq : c^2 = 1-t) :
    |(1+a+b+e)/c - (1+a+b+t/2)| ≤
      2*|e| + 2*t*(|a|+|b|) + 3*t^2 := by
  have hc0 : 0 < c := by linarith
  have hidentity : c * ((1+a+b+e)/c - (1+a+b+t/2)) =
      e + (1-c)*(a+b) + (1-c-c*t/2) := by
    have hcancel : c * ((1+a+b+e)/c) = 1+a+b+e :=
      (mul_comm _ _).trans (div_mul_cancel₀ _ hc0.ne')
    rw [mul_sub, hcancel]
    ring
  have hsmall : 1-c ≤ t := by
    have hf : (1-c)*(1+c) = t := by linarith only [hsq, show (1-c)*(1+c) = 1-c^2 by ring]
    nlinarith only [hf, mul_nonneg (sub_nonneg.mpr hc1) hc0.le]
  have hh : 1-c-c*t/2 = (1-c)^2*(2+c)/2 := by
    rw [show t = 1-c^2 by linarith only [hsq]]
    ring
  have hh0 : 0 ≤ 1-c-c*t/2 := by
    rw [hh]
    positivity
  have hh1 : 1-c-c*t/2 ≤ (3/2)*t^2 := by
    rw [hh]
    have hs : (1-c)^2 ≤ t^2 := (sq_le_sq₀ (sub_nonneg.mpr hc1) ht).mpr hsmall
    have hu : 2+c ≤ 3 := by linarith
    nlinarith only [mul_le_mul hs hu (by linarith : 0 ≤ 2+c) (sq_nonneg t)]
  have hbnd : (1-c)*|a+b| ≤ t*(|a|+|b|) :=
    mul_le_mul hsmall (abs_add_le a b) (abs_nonneg _) ht
  have habs : c * |(1+a+b+e)/c - (1+a+b+t/2)| ≤
      |e| + t*(|a|+|b|) + (3/2)*t^2 := by
    have hmul : c * |(1+a+b+e)/c - (1+a+b+t/2)| =
        |c * ((1+a+b+e)/c - (1+a+b+t/2))| := by
      rw [abs_mul, abs_of_pos hc0]
    rw [hmul, hidentity]
    calc
      |e + (1-c)*(a+b) + (1-c-c*t/2)| ≤
          |e| + |(1-c)*(a+b)| + |1-c-c*t/2| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc1), abs_of_nonneg hh0]
        exact add_le_add (add_le_add_right hbnd _) hh1
  have hm := mul_le_mul_of_nonneg_right hc
    (abs_nonneg ((1+a+b+e)/c - (1+a+b+t/2)))
  linarith only [hm, habs]

end TuranConvex
