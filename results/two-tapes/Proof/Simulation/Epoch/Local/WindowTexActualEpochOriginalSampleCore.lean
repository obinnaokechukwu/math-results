module
public import WindowTexUnitOriginalPreDriverReportAccept
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The exact logical one-step displacement at an original source
index. Undefined positions have a harmless zero value, but every
accepted interval used below is proved to have its original command
at every index. This single source-derived sample family is shared by
all child blocks and all ancestor tags, with no resampling. -/
def texEpochOriginalSourceMotion {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (index : Nat) (lane : Fin k) : Int :=
  match source index with
  | none => 0
  | some cmd => (texUnitMotionFromOriginal (cmd lane).2).delta

noncomputable def texEpochOriginalSourceSample {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart t : Nat) (lane : Fin k) : ℝ :=
  (texEpochOriginalSourceMotion source (epochStart+t) lane : ℝ)

theorem texEpochOriginalSourceSampleSquareLeOne {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (epochStart t : Nat) (lane : Fin k) :
    (texEpochOriginalSourceSample source epochStart t lane)^2≤1 := by
  unfold texEpochOriginalSourceSample texEpochOriginalSourceMotion
  cases present : source (epochStart+t) with
  | none => norm_num
  | some cmd =>
    cases motion : (cmd lane).2 <;> norm_num [texUnitMotionFromOriginal,motion,Motion.delta]

end TwoTapes.Physical.Preparation
