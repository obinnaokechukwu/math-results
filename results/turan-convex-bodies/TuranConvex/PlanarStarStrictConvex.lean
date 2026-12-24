module
public import TuranConvex.ConcreteStar
import all TuranConvex.ConcreteStar
import Mathlib.Analysis.Convex.Strict
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace TuranConvex

/-- The literal parabolic-arc witness is strictly convex, including open
vertical chords through distinct boundary points. -/
theorem planarStarBody_strictConvex : StrictConvex ℝ planarStarBody := by
  intro u hu v hv huv a b ha hb hab
  apply star_interior_of_lt
  change starValue u ≤ 1 at hu
  change starValue v ≤ 1 at hv
  have h₀ := starValue_abs_combo a b (u 0) (v 0) ha.le hb.le
  have h₁ := starValue_abs_combo a b (u 1) (v 1) ha.le hb.le
  have hsq_id : a*(u 0)^2+b*(v 0)^2-(a*u 0+b*v 0)^2 = a*b*(u 0-v 0)^2 := by
    linear_combination -(a*(u 0)^2+b*(v 0)^2)*hab
  have habpos : 0 < a*b := mul_pos ha hb
  have hsq : (a*u 0+b*v 0)^2 ≤ a*(u 0)^2+b*(v 0)^2 := by
    linarith [mul_nonneg habpos.le (sq_nonneg (u 0-v 0))]
  have hmax : max 0 (|a*u 0+b*v 0|-1/4) ≤
      a*(max 0 (|u 0|-1/4))+b*(max 0 (|v 0|-1/4)) := by
    apply max_le
    · positivity
    · linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (|u 0|-1/4)) ha.le,
        mul_le_mul_of_nonneg_left (le_max_right 0 (|v 0|-1/4)) hb.le]
  have hcombo : starValue (a • u + b • v) ≤ a * starValue u + b * starValue v := by
    unfold starValue
    change |a*u 1+b*v 1|+(a*u 0+b*v 0)^2+|a*u 0+b*v 0|+
      max 0 (|a*u 0+b*v 0|-1/4) ≤ _
    linarith
  by_cases hux : starValue u < 1
  · have hA : a * starValue u < a * 1 := mul_lt_mul_of_pos_left hux ha
    have hB : b * starValue v ≤ b * 1 := mul_le_mul_of_nonneg_left hv hb.le
    exact hcombo.trans_lt (by linarith)
  by_cases hvx : starValue v < 1
  · have hA : a * starValue u ≤ a * 1 := mul_le_mul_of_nonneg_left hu ha.le
    have hB : b * starValue v < b * 1 := mul_lt_mul_of_pos_left hvx hb
    exact hcombo.trans_lt (by linarith)
  have hu1 : starValue u = 1 := le_antisymm hu (le_of_not_gt hux)
  have hv1 : starValue v = 1 := le_antisymm hv (le_of_not_gt hvx)
  by_cases hx' : u 0 = v 0
  · have hy' : u 1 ≠ v 1 := by
      intro hy
      apply huv
      ext i
      fin_cases i
      · exact hx'
      · exact hy
    have hyabs : |u 1| = |v 1| := by
      unfold starValue at hu1 hv1
      rw [hx'] at hu1
      linarith
    have hysq : (u 1)^2 = (v 1)^2 := by
      calc
        (u 1)^2 = |u 1|^2 := (sq_abs _).symm
        _ = |v 1|^2 := by rw [hyabs]
        _ = (v 1)^2 := sq_abs _
    have hproduct : (u 1-v 1)*(u 1+v 1)=0 := by nlinarith [hysq]
    have hyOpp : v 1 = -(u 1) := by
      have hsum := (mul_eq_zero.mp hproduct).resolve_left (sub_ne_zero.mpr hy')
      linarith
    have hnow : u 1 ≠ 0 := by
      intro hzero
      apply hy'
      rw [hyOpp,hzero,neg_zero]
    have haDiff : |a-b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hvertical : |a*u 1+b*v 1| < a*|u 1|+b*|v 1| := by
      rw [hyOpp, abs_neg, ← add_mul, hab, one_mul,
        show a*u 1+b*-(u 1) = (a-b)*(u 1) by ring, abs_mul]
      simpa only [one_mul] using mul_lt_mul_of_pos_right haDiff (abs_pos.mpr hnow)
    have hus : a * starValue u + b * starValue v = 1 := by
      rw [hu1,hv1,mul_one,mul_one,hab]
    unfold starValue at hus ⊢
    change |a*u 1+b*v 1|+(a*u 0+b*v 0)^2+|a*u 0+b*v 0|+
      max 0 (|a*u 0+b*v 0|-1/4) < 1
    linarith
  · have hsqStrict : (a*u 0+b*v 0)^2 < a*(u 0)^2+b*(v 0)^2 := by
      have hh := mul_pos habpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx'))
      linarith
    have hus : a * starValue u + b * starValue v = 1 := by
      rw [hu1,hv1,mul_one,mul_one,hab]
    unfold starValue at hus ⊢
    change |a*u 1+b*v 1|+(a*u 0+b*v 0)^2+|a*u 0+b*v 0|+
      max 0 (|a*u 0+b*v 0|-1/4) < 1
    linarith

end TuranConvex
