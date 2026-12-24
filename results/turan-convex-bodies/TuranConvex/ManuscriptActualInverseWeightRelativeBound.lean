module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- The actual inverse-support Taylor error gives the O(|s|)
relative density estimate before any energy transfer. Here u=h_s−1,
w=h_s^(-D), t=|s|, and |u|≤B t. -/
public theorem manuscript_actual_inverse_weight_relative_bound
    (D B t u w : ℝ) (hD : 0 ≤ D) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : |u| ≤ B*t)
    (herr : |w-(1-D*u+D*(D+1)/2*u^2)| ≤ t^2) :
    |w-1| ≤ (D*B+D*(D+1)/2*B^2+1)*t := by
  let c := D*(D+1)/2
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hD (add_nonneg hD zero_le_one)) zero_le_two
  have hU2 : |u^2| ≤ B^2*t^2 := by
    rw [abs_of_nonneg (sq_nonneg _),←mul_pow]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have ht2 : t^2 ≤ t := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have heq : w-1 = (w-(1-D*u+c*u^2))+(-D*u+c*u^2) := by ring
  rw [heq]
  calc
    _ ≤ |w-(1-D*u+c*u^2)|+|-D*u+c*u^2| := abs_add_le _ _
    _ ≤ |w-(1-D*u+c*u^2)|+(|-D*u|+|c*u^2|) :=
      add_le_add le_rfl (abs_add_le _ _)
    _ = |w-(1-D*u+c*u^2)|+(D*|u|+c*|u^2|) := by
      rw [abs_mul (-D) u,abs_mul c (u^2),abs_neg,abs_of_nonneg hD,abs_of_nonneg hc]
    _ ≤ t^2+(D*(B*t)+c*(B^2*t^2)) :=
      add_le_add herr (add_le_add (mul_le_mul_of_nonneg_left hu hD)
        (mul_le_mul_of_nonneg_left hU2 hc))
    _ = D*B*t+(c*B^2+1)*t^2 := by ring
    _ ≤ D*B*t+(c*B^2+1)*t :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht2
        (add_nonneg (mul_nonneg hc (sq_nonneg _)) zero_le_one))
    _ = _ := by dsimp [c]; ring

end TuranConvex
