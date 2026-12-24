module
public import TuranConvex.ManuscriptBanachMidpointMinimizer
public import TuranConvex.ManuscriptLpTwoParallelogram
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory

namespace TuranConvex

public theorem manuscript_Lp2_closed_isometry_range_nearest
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) (z : Lp ℂ 2 μ) :
    ∃ v ∈ T.toLinearMap.range,
      ∀ w ∈ T.toLinearMap.range, ‖z - v‖ ≤ ‖z - w‖ := by
  let L := Lp ℂ 2 μ
  let R : Submodule ℂ L := T.toLinearMap.range
  have hcomp : IsComplete (R : Set L) := T.isometry.isUniformInducing.isComplete_range
  have hconv : Convex ℝ (R : Set L) := (R.restrictScalars ℝ).convex
  obtain ⟨v, hv, hminimal⟩ :=
    manuscript_exists_norm_eq_iInf_of_complete_convex_of_parallelogram
      (F := L) manuscript_complex_Lp2_parallelogram ⟨0, R.zero_mem⟩ hcomp hconv z
  refine ⟨v, hv, ?_⟩
  intro w hw
  have hb : BddBelow (Set.range (fun w : R => ‖z - (w : L)‖)) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  exact hminimal.trans_le (ciInf_le hb (⟨w, hw⟩ : R))

end TuranConvex
