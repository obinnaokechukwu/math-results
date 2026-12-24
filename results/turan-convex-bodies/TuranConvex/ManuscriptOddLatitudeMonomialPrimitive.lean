module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- The coefficient-wise primitive in the odd latitude branch. With u = 1 - y²,
the primitive of c y u^(β+j) is -c u^(β+j+1)/(2(β+j+1)). -/
public theorem manuscript_odd_latitude_monomial_primitive
    (β c y : ℝ) (j : ℕ) (hβ : -1 < β) (hy : 0 < 1-y^2) :
    HasDerivAt (fun x : ℝ =>
      (-c / (2 * (β+(j:ℝ)+1))) * (1-x^2) ^ (β+(j:ℝ)+1))
      (c*y*(1-y^2)^(β+(j:ℝ))) y := by
  let a : ℝ := β+(j:ℝ)+1
  have ha : 0 < a := by
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
    dsimp [a]
    linarith
  have hd : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*y)) y := by
    have H := ((hasDerivAt_id y).pow 2).const_sub (1:ℝ)
    convert H using 1
    · funext z
      rfl
    · simp only [id_eq]
      norm_num
  have hp := (hd.rpow_const (Or.inl hy.ne') (p := a)).const_mul (-c/(2*a))
  have hExp : a-1 = β+(j:ℝ) := by dsimp [a]; ring
  rw [hExp] at hp
  convert hp using 1
  field_simp [ha.ne']

end TuranConvex
