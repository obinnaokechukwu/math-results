module

public import LowerOverlap
public import TrailingOriginalObservedVisitCuts

@[expose] public section

/-! Attach the original overlap model to the successful original bounded run. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The original measured visits of this one successful bounded run.
The cut is its verified reply-time clock; the scan is the pre-move
head already present in its same recorded transition. -/
def trailingOriginalMeasuredVisits
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows)) :
    TwoTapes.LowerOverlap.StagedVisits p T rows.length :=
  let rc := trailingOriginalObservedReplyCuts M source coins T K observed
  { cut := rc.cut
    cut_mono := by intro a b hab; exact rc.cut_mono hab
    cut_zero := rc.cut_zero
    cut_final := rc.cut_final
    scan := fun tick tape => (rows[tick.val]'tick.isLt).workHeadsBefore tape }

/-- There is no change of reply-cut clock in the physical overlap model. -/
theorem trailing_original_measured_visits_cut
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows))
    (d : Nat) :
    (trailingOriginalMeasuredVisits M source coins T K observed).cut d =
      trailingOriginalReplyCutTime rows d :=
  rfl

/-- The finite work cell really is the incoming head on the same row. -/
theorem trailing_original_measured_visits_scan
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows))
    (tick : Fin rows.length) (tape : Fin p) :
    (trailingOriginalMeasuredVisits M source coins T K observed).scan tick tape =
      (rows[tick.val]'tick.isLt).workHeadsBefore tape :=
  rfl

/-- Exact old finite set membership, in terms of actual pre-move scans
and literal old reply ordinals of the same successful bounded trace. -/
theorem trailing_original_visited_between_iff_actual_scan
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows))
    (lo hi : Nat) (tape : Fin p) (cell : Int) :
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    (tape, cell) ∈ TwoTapes.LowerOverlap.visitedBetween measured lo hi ↔
      ∃ tick : Fin rows.length,
        (lo ≤ (rows[tick.val]'tick.isLt).ordinalBefore ∧
          (rows[tick.val]'tick.isLt).ordinalBefore < hi) ∧
        (rows[tick.val]'tick.isLt).workHeadsBefore tape = cell := by
  intro measured
  unfold TwoTapes.LowerOverlap.visitedBetween
  constructor
  · intro member
    obtain ⟨⟨tick, otherTape⟩, accepted, seen⟩ := Finset.mem_image.mp member
    have sameTape : otherTape = tape := congrArg Prod.fst seen
    subst otherTape
    have window := (Finset.mem_filter.mp accepted).2
    have oldOrd := (trailing_original_observed_child_scan_index_iff M source coins T K observed
      lo hi tick.val tick.isLt).mp window
    exact ⟨tick, oldOrd, congrArg Prod.snd seen⟩
  · rintro ⟨tick, oldOrd, seen⟩
    have window := (trailing_original_observed_child_scan_index_iff M source coins T K observed
      lo hi tick.val tick.isLt).mpr oldOrd
    apply Finset.mem_image.mpr
    exact ⟨(tick, tape), Finset.mem_filter.mpr ⟨Finset.mem_univ _, window⟩, Prod.ext rfl seen⟩

/-- The original finite sibling overlap means a visit to the same
physical tape cell on both sides of this actual child entry. -/
theorem trailing_original_sibling_overlap_iff_actual_scans
    {p b H : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K leaf base : Nat) {start finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (finish, rows))
    (v : TwoTapes.LowerOverlap.Parent b H) (j : Fin b) (tape : Fin p) (cell : Int) :
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let lo := TwoTapes.LowerOverlap.parentStart b H leaf base v
    let width := TwoTapes.LowerOverlap.childWidth b H leaf v.1
    let mid := lo + j.val * width
    let hi := mid + width
    (tape, cell) ∈ TwoTapes.LowerOverlap.siblingOverlap measured b H leaf base v j ↔
      (∃ prev : Fin rows.length,
        (lo ≤ (rows[prev.val]'prev.isLt).ordinalBefore ∧
          (rows[prev.val]'prev.isLt).ordinalBefore < mid) ∧
        (rows[prev.val]'prev.isLt).workHeadsBefore tape = cell) ∧
      (∃ later : Fin rows.length,
        (mid ≤ (rows[later.val]'later.isLt).ordinalBefore ∧
          (rows[later.val]'later.isLt).ordinalBefore < hi) ∧
        (rows[later.val]'later.isLt).workHeadsBefore tape = cell) := by
  intro measured lo width mid hi
  change (tape, cell) ∈
    (TwoTapes.LowerOverlap.visitedBetween measured lo mid ∩
      TwoTapes.LowerOverlap.visitedBetween measured mid hi) ↔ _
  rw [Finset.mem_inter]
  exact and_congr
    (trailing_original_visited_between_iff_actual_scan M source coins T K observed lo mid tape cell)
    (trailing_original_visited_between_iff_actual_scan M source coins T K observed mid hi tape cell)

end TwoTapes.TrailingInput
