module
public import Turan.Standalone.PoissonWeight
public import Mathlib.Analysis.Complex.Norm

open scoped BigOperators

namespace TuranLiteralPoisson

public theorem weight_complex_norm_le_one {d : ℕ} (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) : ‖(↑(weight a x) : ℂ)‖ ≤ 1 := by
  have h₀ : 0 ≤ weight a x := (weight_pos_mono_tendsto x).1 a
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
  unfold weight
  refine Finset.prod_le_one₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))

end TuranLiteralPoisson
