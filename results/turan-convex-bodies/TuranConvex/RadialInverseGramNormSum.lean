module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace TuranConvex

/-- The exact inverse radial Gram norms sum to the intrinsic geometric
eigenvalue coefficient. This is the numerical equality matching the
finite-centre spectral energy and the geometric Q. -/
public theorem radial_inverse_gram_norm_sum
    (D : ℝ) (hD : 0<D) (n : ℕ) :
    let lam := D/2
    D^2*(∑ j ∈ Finset.range n, (lam+2*((j:ℝ)+1))/lam) =
      (D/2)*((2*((n:ℝ)+1))*(2*((n:ℝ)+1)+D-2)-2*D) := by
  intro lam
  have hlam : lam ≠ 0 := by
    dsimp only [lam]
    exact div_ne_zero hD.ne' (by norm_num)
  have hSum (r : ℕ) : (∑ j ∈ Finset.range r, (lam+2*((j:ℝ)+1))/lam) =
      (r:ℝ)*((r:ℝ)+1+lam)/lam := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      field_simp [hlam]; ring
  rw [hSum]
  dsimp only [lam]
  field_simp [hD.ne']; ring

end TuranConvex
