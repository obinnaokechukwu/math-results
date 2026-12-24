module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace TuranConvex

/-- The exact order of cancellation in TeX lines 1006–1009: invert the
normalized original-body volume X and subtract the normalized polar Y.
The second-order term is L²−Q−R; opposite linear terms cancel before
replacing the actual support deformation by its derivative. -/
public theorem manuscript_actual_reciprocal_minus_polar_second_order
    (X Y L Q R e ell q t : ℝ)
    (hXlower : (1:ℝ)/2 ≤ X)
    (hX : |X-(1+L+Q)| ≤ e*t^2) (hY : |Y-(1-L+R)| ≤ e*t^2)
    (hL : |L| ≤ ell*t) (hQ : |Q| ≤ q*t^2) :
    |X⁻¹-Y-(L^2-Q-R)| ≤ 2*e*t^2 +
      2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)
        +(ell*t)^2*(ell*t+(q+e)*t^2)) := by
  let A := X-1-L
  have hxpos : 0 < X := by linarith only [hXlower]
  have hInv : |X⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos hxpos, ← one_div]
    exact (div_le_iff₀ hxpos).2 (by linarith only [hXlower])
  have hAerr : |A-Q| ≤ e*t^2 := by
    have hh : A-Q = X-(1+L+Q) := by dsimp [A]; ring
    rw [hh]
    exact hX
  have hA : |A| ≤ (q+e)*t^2 := by
    calc
      |A| = |(A-Q)+Q| := by rw [sub_add_cancel]
      _ ≤ |A-Q|+|Q| := abs_add_le _ _
      _ ≤ e*t^2+q*t^2 := add_le_add hAerr hQ
      _ = _ := by ring
  have hA0 : 0 ≤ (q+e)*t^2 := (abs_nonneg _).trans hA
  have hZ : |L+A| ≤ ell*t+(q+e)*t^2 :=
    (abs_add_le _ _).trans (add_le_add hL hA)
  have hTwo : |2*L+A| ≤ 2*ell*t+(q+e)*t^2 := by
    calc
      _ ≤ |2*L|+|A| := abs_add_le _ _
      _ = 2*|L|+|A| := by rw [abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2*(ell*t)+(q+e)*t^2 := add_le_add (mul_le_mul_of_nonneg_left hL zero_le_two) hA
      _ = _ := by ring
  have hSq : |L^2| ≤ (ell*t)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hL 2
  have hN : |A*(2*L+A)-L^2*(L+A)| ≤
      (q+e)*t^2*(2*ell*t+(q+e)*t^2)+(ell*t)^2*(ell*t+(q+e)*t^2) := by
    have hNA : |A*(2*L+A)| ≤ (q+e)*t^2*(2*ell*t+(q+e)*t^2) := by
      rw [abs_mul]
      exact mul_le_mul hA hTwo (abs_nonneg _) hA0
    have hNL : |L^2*(L+A)| ≤ (ell*t)^2*(ell*t+(q+e)*t^2) := by
      rw [abs_mul]
      exact mul_le_mul hSq hZ (abs_nonneg _) (sq_nonneg _)
    calc
      _ = |A*(2*L+A)+(-(L^2*(L+A)))| := by rw [sub_eq_add_neg]
      _ ≤ |A*(2*L+A)|+|-(L^2*(L+A))| := abs_add_le _ _
      _ = |A*(2*L+A)|+|L^2*(L+A)| := by rw [abs_neg]
      _ ≤ _ := add_le_add hNA hNL
  have hCross :
      |(A*(2*L+A)-L^2*(L+A))*X⁻¹| ≤
      2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)+(ell*t)^2*(ell*t+(q+e)*t^2)) := by
    rw [abs_mul]
    calc
      _ ≤ ((q+e)*t^2*(2*ell*t+(q+e)*t^2)+(ell*t)^2*(ell*t+(q+e)*t^2))*2 :=
        mul_le_mul hN hInv (abs_nonneg _) ((abs_nonneg _).trans hN)
      _ = _ := by ring
  have hid : X⁻¹-Y-(L^2-Q-R) =
      (-(A-Q)-(Y-(1-L+R)))+(A*(2*L+A)-L^2*(L+A))*X⁻¹ := by
    dsimp [A]
    field_simp [hxpos.ne']
    ring
  rw [hid]
  calc
    _ ≤ |-(A-Q)-(Y-(1-L+R))|+|(A*(2*L+A)-L^2*(L+A))*X⁻¹| := abs_add_le _ _
    _ ≤ (|A-Q|+|Y-(1-L+R)|)+|(A*(2*L+A)-L^2*(L+A))*X⁻¹| := by
      apply add_le_add_left
      calc
        _ = |-(A-Q)+(-(Y-(1-L+R)))| := by rw [sub_eq_add_neg]
        _ ≤ |-(A-Q)|+|-(Y-(1-L+R))| := abs_add_le _ _
        _ = _ := by rw [abs_neg,abs_neg]
    _ ≤ e*t^2+e*t^2+
      2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)+(ell*t)^2*(ell*t+(q+e)*t^2)) :=
        add_le_add (add_le_add hAerr hY) hCross
    _ = _ := by ring

end TuranConvex
