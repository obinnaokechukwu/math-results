module

public import TrailingOriginalMeasuredSharedWorkPatch
public import TrailingOriginalWorkHeadDistance
public import TrailingOriginalWorkRebase

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

abbrev TrailingOriginalLocalWorkCell (p width : Nat) := Fin p × Fin width

/-- An absolute coordinate is used only to construct the finite
description and verify the replay, never by the decoder below. -/
def trailingOriginalAbsoluteStripCell {p width : Nat} (origin : Fin p → Int)
    (cell : TrailingOriginalLocalWorkCell p width) : Cell p :=
  (cell.1, (cell.2.val : Int) + origin cell.1)

noncomputable def trailingOriginalLocalOverlapMask {p width : Nat} (origin : Fin p → Int)
    (paid : Finset (Cell p)) : Finset (TrailingOriginalLocalWorkCell p width) :=
  Finset.univ.filter (fun c => trailingOriginalAbsoluteStripCell origin c ∈ paid)

/-- A decoder reads a finite parent frame and finite local overlap
symbols. Reading off the given frame fails; all usable entries are
actual alphabet symbols, not pairs with an extra presence bit. -/
def trailingOriginalReadPatchedStrip {p width : Nat} {Sym : Type}
    (frame : Fin p → Fin width → Sym)
    (mask : Finset (TrailingOriginalLocalWorkCell p width))
    (values : {c : TrailingOriginalLocalWorkCell p width // c ∈ mask} → Sym) : TapeView p Sym :=
  fun c =>
    if inStrip : 0 ≤ c.2 ∧ c.2.toNat < width then
      let atCell : TrailingOriginalLocalWorkCell p width := (c.1, ⟨c.2.toNat, inStrip.2⟩)
      if h : atCell ∈ mask then some (values ⟨atCell, h⟩)
      else some (frame atCell.1 atCell.2)
    else none

private theorem original_local_mask_means_real_overlap {p width : Nat}
    (origin : Fin p → Int) (paid : Finset (Cell p))
    (cell : TrailingOriginalLocalWorkCell p width) :
    cell ∈ trailingOriginalLocalOverlapMask origin paid ↔
      trailingOriginalAbsoluteStripCell origin cell ∈ paid := by
  simp [trailingOriginalLocalOverlapMask]

private theorem original_absolute_strip_cell_injective {p width : Nat} (origin : Fin p → Int) :
    Function.Injective (trailingOriginalAbsoluteStripCell (width := width) origin) := by
  intro a b eq
  obtain ⟨i, first⟩ := a
  obtain ⟨j, second⟩ := b
  have sameTape : i = j := congrArg Prod.fst eq
  subst j
  have sameAddr : (first.val : Int) + origin i = (second.val : Int) + origin i := congrArg Prod.snd eq
  have sameIndex : first.val = second.val := by omega
  exact congrArg (fun off : Fin width => (i, off)) (Fin.ext sameIndex)

/-- The local payload has at most as many symbols as the genuinely
measured physical overlap used by the original charge. -/
theorem trailing_original_local_overlap_symbols_at_most_paid {p width : Nat}
    (origin : Fin p → Int) (paid : Finset (Cell p)) :
    (trailingOriginalLocalOverlapMask (width := width) origin paid).card ≤ paid.card := by
  let place : TrailingOriginalLocalWorkCell p width ↪ Cell p :=
    ⟨trailingOriginalAbsoluteStripCell origin, original_absolute_strip_cell_injective origin⟩
  rw [← Finset.card_map place (s := trailingOriginalLocalOverlapMask origin paid)]
  apply Finset.card_le_card
  intro cell found
  obtain ⟨localCell, mem, same⟩ := Finset.mem_map.mp found
  rw [← same]
  exact (original_local_mask_means_real_overlap origin paid localCell).mp mem

private theorem original_real_symbol_getD {Sym : Type} (s : Option Sym) (blank : Sym)
    (present : s.isSome = true) : some (s.getD blank) = s := by
  cases s with
  | none => simp at present
  | some _ => rfl

private theorem original_patched_strip_at_local_offset {p width : Nat} {Sym : Type}
    (frame : Fin p → Fin width → Sym)
    (mask : Finset (TrailingOriginalLocalWorkCell p width))
    (values : {c : TrailingOriginalLocalWorkCell p width // c ∈ mask} → Sym)
    (i : Fin p) (offset : Fin width) :
    trailingOriginalReadPatchedStrip frame mask values (i, (offset.val : Int)) =
      if h : (i, offset) ∈ mask then some (values ⟨(i, offset), h⟩) else some (frame i offset) := by
  have valid : 0 ≤ (offset.val : Int) ∧ (offset.val : Int).toNat < width := by
    simp [offset.isLt]
  have same : (⟨(offset.val : Int).toNat, valid.2⟩ : Fin width) = offset := Fin.ext (by simp)
  unfold trailingOriginalReadPatchedStrip
  rw [dite_eq_left valid]
  simp only [same]

/-- Trace soundness for the actual finite work decoder. The only
successful inputs here are genuine observed child runs. The covering
chart and work-patch agreement are precisely the independently proved
original facts, rather than a conjectured guessed-tape success.

Outside-read equality is not needed. The decoder's tape consists
only of the finite parent strip plus a finite table of relative
overlap symbols, and it rejects off-strip reads. -/
theorem trailing_original_child_replays_from_finite_patched_strip
    {p width : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (origin : Fin p → Int) (blank : Sym) (parentTape : TapeView p Sym) (paid : Finset (Cell p))
    (cut fuel : Nat) {entry finish : TrailingState p Q Sym Cmd}
    {rows : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins cut fuel entry = some (finish, rows))
    (chart : ∀ report ∈ rows, ∀ i : Fin p, ∃ offset : Fin width,
      report.workHeadsBefore i = (offset.val : Int) + origin i)
    (patch : Agrees (trailingOriginalReportWorkFootprint rows)
      ⟨entry.work.header, trailingOriginalApplySharedWorkPatch parentTape paid
        (fun c => entry.work.tape c.val)⟩ entry.work) :
    let mask := trailingOriginalLocalOverlapMask (width := width) origin paid
    let frame (i : Fin p) (j : Fin width) :=
      (parentTape (trailingOriginalAbsoluteStripCell origin (i, j))).getD blank
    let values (c : {c : TrailingOriginalLocalWorkCell p width // c ∈ mask}) :=
      (entry.work.tape (trailingOriginalAbsoluteStripCell origin c.val)).getD blank
    let rebased := trailingOriginalRebaseState origin entry
    let start := { rebased with work := { rebased.work with tape := trailingOriginalReadPatchedStrip frame mask values } }
    ∃ replayFinish, runTrailingToReply M source coins cut fuel start =
      some (replayFinish, rows.map (trailingOriginalRebaseReport origin)) := by
  intro mask frame values rebased start
  have observation := trailing_original_actual_completed_run_rebases M source coins origin cut fuel observed
  have symbols := (trailing_original_observed_work_distance_and_entry_symbols M source coins cut fuel observed).2
  have same : Agrees (trailingOriginalReportWorkFootprint
      (rows.map (trailingOriginalRebaseReport origin))) start.work rebased.work := by
    refine ⟨rfl, ?_⟩
    intro c hit
    obtain ⟨shifted, included, realized⟩ := hit
    obtain ⟨report, seen, sameReport⟩ := List.mem_map.mp included
    subst shifted
    change c.2 = report.workHeadsBefore c.1 - origin c.1 at realized
    obtain ⟨offset, equation⟩ := chart report seen c.1
    have position : c.2 = (offset.val : Int) := by omega
    let key : TrailingOriginalLocalWorkCell p width := (c.1, offset)
    let originalCell : Cell p := (c.1, report.workHeadsBefore c.1)
    have abs : trailingOriginalAbsoluteStripCell origin key = originalCell := by
      change (c.1, (offset.val : Int) + origin c.1) = (c.1, report.workHeadsBefore c.1)
      rw [equation]
    have tapePos : (c.1, c.2 + origin c.1) = originalCell := by
      change (c.1, c.2 + origin c.1) = (c.1, report.workHeadsBefore c.1)
      rw [position, equation]
    have cursorCell : c = (c.1, (offset.val : Int)) := Prod.ext rfl position
    have actualSymbol : (entry.work.tape originalCell).isSome = true := (symbols report seen c.1).1
    change trailingOriginalReadPatchedStrip frame mask values c =
      entry.work.tape (c.1, c.2 + origin c.1)
    rw [tapePos]
    conv_lhs => rw [cursorCell]
    rw [original_patched_strip_at_local_offset]
    change (if h : key ∈ mask then some (values ⟨key, h⟩) else some (frame c.1 offset)) =
      entry.work.tape originalCell
    by_cases kept : key ∈ mask
    · rw [dite_eq_left kept]
      change some ((entry.work.tape (trailingOriginalAbsoluteStripCell origin key)).getD blank) =
        entry.work.tape originalCell
      rw [abs]
      exact original_real_symbol_getD (entry.work.tape originalCell) blank actualSymbol
    · rw [dite_eq_right kept]
      have noPatch : originalCell ∉ paid := by
        intro inPaid
        apply kept
        apply (original_local_mask_means_real_overlap origin paid key).mpr
        rw [abs]
        exact inPaid
      have originalShared := patch.tape originalCell ⟨report, seen, rfl⟩
      change trailingOriginalApplySharedWorkPatch parentTape paid (fun d => entry.work.tape d.val)
        originalCell = entry.work.tape originalCell at originalShared
      unfold trailingOriginalApplySharedWorkPatch at originalShared
      rw [dite_eq_right noPatch] at originalShared
      change some ((parentTape (trailingOriginalAbsoluteStripCell origin key)).getD blank) =
        entry.work.tape originalCell
      rw [abs, originalShared]
      exact original_real_symbol_getD (entry.work.tape originalCell) blank actualSymbol
  obtain ⟨replayFinish, found, _, _, _⟩ :=
    trailing_original_observed_replays_on_report_work_footprint M source coins cut fuel observation
      start same rfl rfl
  exact ⟨replayFinish, found⟩

end TwoTapes.TrailingInput
