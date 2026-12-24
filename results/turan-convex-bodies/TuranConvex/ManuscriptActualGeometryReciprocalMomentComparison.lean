module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import TuranConvex.ManuscriptActualReciprocalMinusPolarSecondOrder

namespace TuranConvex

/-- Substitution of the actual geometric first and square moments into
the reciprocal-minus-polar expansion. The signed coefficient matches
the paper's d/2 gradient energy − d² variance exactly. -/
public theorem manuscript_actual_geometry_reciprocal_moment_comparison
    (D m u v B M t e X Y : ℝ)
    (hD : 1 ≤ D)
    (hm : |m| ≤ B*t) (hu0 : 0 ≤ u) (hu : u ≤ B^2*t^2)
    (hv0 : 0 ≤ v) (hv : v ≤ M^2*t^2)
    (hX : |X-(1+D*m+D*(D-1)/2*u-D/2*v)| ≤ e*t^2)
    (hY : |Y-(1-D*m+D*(D+1)/2*u)| ≤ e*t^2) :
    let ell := D*B
    let q := D*(D-1)/2*B^2+D/2*M^2
    ell*t+(q+e)*t^2 ≤ 1/2 →
    |X⁻¹-Y-(D/2*v-D^2*(u-m^2))| ≤ 2*e*t^2 +
      2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)
        +(ell*t)^2*(ell*t+(q+e)*t^2)) := by
  intro ell q hsmall
  let L := D*m
  let Q := D*(D-1)/2*u-D/2*v
  let R := D*(D+1)/2*u
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hA0 : 0 ≤ D*(D-1)/2 :=
    div_nonneg (mul_nonneg hD0 (sub_nonneg.mpr hD)) zero_le_two
  have hC0 : 0 ≤ D/2 := div_nonneg hD0 zero_le_two
  have hL : |L| ≤ ell*t := by
    change |D*m| ≤ D*B*t
    rw [abs_mul,abs_of_nonneg hD0]
    calc
      _ ≤ D*(B*t) := mul_le_mul_of_nonneg_left hm hD0
      _ = _ := by ring
  have hQ : |Q| ≤ q*t^2 := by
    change |D*(D-1)/2*u-D/2*v| ≤ (D*(D-1)/2*B^2+D/2*M^2)*t^2
    calc
      _ = |D*(D-1)/2*u+(-(D/2*v))| := by rw [sub_eq_add_neg]
      _ ≤ |D*(D-1)/2*u|+|-(D/2*v)| := abs_add_le _ _
      _ = D*(D-1)/2*u+D/2*v := by
        rw [abs_neg,abs_of_nonneg (mul_nonneg hA0 hu0),abs_of_nonneg (mul_nonneg hC0 hv0)]
      _ ≤ D*(D-1)/2*(B^2*t^2)+D/2*(M^2*t^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hA0) (mul_le_mul_of_nonneg_left hv hC0)
      _ = _ := by ring
  have hX' : |X-(1+L+Q)| ≤ e*t^2 := by
    have heq : 1+L+Q = 1+D*m+D*(D-1)/2*u-D/2*v := by dsimp [L,Q]; ring
    rw [heq]
    exact hX
  have hY' : |Y-(1-L+R)| ≤ e*t^2 := hY
  have hXclose : |X-1| ≤ ell*t+(q+e)*t^2 := by
    have heq : X-1 = (X-(1+L+Q))+(L+Q) := by ring
    rw [heq]
    calc
      _ ≤ |X-(1+L+Q)|+|L+Q| := abs_add_le _ _
      _ ≤ |X-(1+L+Q)|+(|L|+|Q|) := add_le_add_right (abs_add_le _ _) _
      _ ≤ e*t^2+(ell*t+q*t^2) := add_le_add hX' (add_le_add hL hQ)
      _ = _ := by ring
  have hXlower : (1:ℝ)/2 ≤ X := by
    have ht := (abs_le.mp (hXclose.trans hsmall)).1
    linarith only [ht]
  have h := manuscript_actual_reciprocal_minus_polar_second_order
    X Y L Q R e ell q t hXlower hX' hY' hL hQ
  have hCoeff : L^2-Q-R = D/2*v-D^2*(u-m^2) := by
    dsimp [L,Q,R]
    ring
  rwa [hCoeff] at h

end TuranConvex
