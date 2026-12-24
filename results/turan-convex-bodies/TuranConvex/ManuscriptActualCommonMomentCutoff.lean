module
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

open Metric
open scoped ContDiff

namespace TuranConvex

public theorem manuscript_actual_common_moment_cutoff (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ Function.Even χ ∧
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ closedBall 0 (1/8), χ x = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ ball 0 (1/2) := by
  intro E
  let B : ContDiffBump (0 : E) :=
    ⟨1/8,1/4,by norm_num,by norm_num⟩
  refine ⟨B,B.contDiff,B.neg,B.nonneg',?_,B.hasCompactSupport,?_⟩
  · intro x hx
    exact B.one_of_mem_closedBall hx
  · rw [B.tsupport_eq]
    exact closedBall_subset_ball (by norm_num)

end TuranConvex
