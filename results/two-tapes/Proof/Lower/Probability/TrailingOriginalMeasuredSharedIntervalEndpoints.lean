module

public import TrailingOriginalMeasuredVisitAttachment
public import TrailingOriginalWorkScanIntervals
public import TrailingOriginalFiniteIntervalEndpoints

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

private theorem original_exact_slice_has_exact_filtered_scans
    {p : Nat} {Cmd Reply : Type}
    (rows before segment after : List (TrailingReport p Cmd Reply))
    (lo hi : Nat) (tape : Fin p) (cell : Int)
    (joined : rows = before ++ (segment ++ after))
    (earlier : ∀ row ∈ before, row.ordinalBefore < lo)
    (inside : ∀ row ∈ segment, lo ≤ row.ordinalBefore ∧ row.ordinalBefore < hi)
    (later : ∀ row ∈ after, hi ≤ row.ordinalBefore) :
    (∃ id : Fin rows.length, (lo ≤ (rows[id.val]'id.isLt).ordinalBefore ∧
        (rows[id.val]'id.isLt).ordinalBefore < hi) ∧
      (rows[id.val]'id.isLt).workHeadsBefore tape = cell) ↔
    trailingOriginalScannedCoordinate segment tape cell := by
  constructor
  · rintro ⟨id, bounds, atCell⟩
    let row := rows[id.val]'id.isLt
    have belongs : row ∈ rows :=
      List.mem_of_getElem? (List.getElem?_eq_getElem id.isLt)
    change lo ≤ row.ordinalBefore ∧ row.ordinalBefore < hi at bounds
    change row.workHeadsBefore tape = cell at atCell
    rw [joined] at belongs
    rcases List.mem_append.mp belongs with pre | right
    · exact False.elim (Nat.not_lt_of_ge bounds.1 (earlier row pre))
    · rcases List.mem_append.mp right with inSegment | post
      · exact ⟨row, inSegment, atCell⟩
      · exact False.elim (Nat.not_lt_of_ge (later row post) bounds.2)
  · rintro ⟨row, inSegment, atCell⟩
    have belongs : row ∈ rows := by
      rw [joined]
      exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl inSegment)))
    obtain ⟨id, valid, exactRow⟩ := List.getElem_of_mem belongs
    refine ⟨⟨id, valid⟩, ?_⟩
    change (lo ≤ (rows[id]'valid).ordinalBefore ∧ (rows[id]'valid).ordinalBefore < hi) ∧
      (rows[id]'valid).workHeadsBefore tape = cell
    rw [exactRow]
    exact ⟨inside row inSegment, atCell⟩

/-- In one actual fixed-table successful original observation, the
genuinely measured sibling overlap on each tape is the intersection
of its two actual consecutive work scan intervals. Restrict this
intersection to any finite relative strip and it still needs only
two endpoints, including the empty case. No arbitrary sparse mask
or new work cells are serialized. -/
theorem trailing_original_measured_shared_overlap_has_relative_endpoints
    {p b H stripWidth : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (T K leaf base : Nat) (v : TwoTapes.LowerOverlap.Parent b H) (j : Fin b)
    (origin : Fin p → Int)
    {start last parent entry child : TrailingState p Q Sym Cmd}
    {rows pre earlier body after : List (TrailingReport p Cmd Reply)}
    (observed : runTrailingToReply M source coins T K start = some (last, rows))
    (joined : rows = pre ++ (earlier ++ (body ++ after))) :
    let root := TwoTapes.LowerOverlap.parentStart b H leaf base v
    let width := TwoTapes.LowerOverlap.childWidth b H leaf v.1
    let lo := root + j.val * width
    let hi := lo + width
    runTrailingToReply M source coins root K start = some (parent, pre) →
    runTrailingToReply M source coins lo (K - pre.length) parent = some (entry, earlier) →
    runTrailingToReply M source coins hi (K - (pre ++ earlier).length) entry = some (child, body) →
    runTrailingToReply M source coins T (K - (pre ++ earlier).length - body.length) child = some (last, after) →
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H leaf base v j
    ∃ intervals : Fin p → TrailingOriginalRelativeInterval stripWidth,
      ∀ i : Fin p, ∀ offset : Fin stripWidth,
        (i, (offset.val : Int) + origin i) ∈ paid ↔
          trailingOriginalRelativeIntervalContains (intervals i) offset := by
  intro root width lo hi toParent toEntry inChild afterChild measured paid
  have first := trailing_observed_reply_cut_clock M source coins root K toParent
  have second := trailing_observed_reply_cut_clock M source coins lo (K - pre.length) toEntry
  have third := trailing_observed_reply_cut_clock M source coins hi
    (K - (pre ++ earlier).length) inChild
  have lastFacts := trailing_observed_reply_cut_clock M source coins T
    (K - (pre ++ earlier).length - body.length) afterChild
  have preCut (r) (seen : r ∈ pre) : r.ordinalBefore < root := (first.2.2 r seen).2.1
  have earlierCut (r) (seen : r ∈ earlier) : root ≤ r.ordinalBefore ∧ r.ordinalBefore < lo := by
    rw [← first.1]
    exact ⟨(second.2.2 r seen).1, (second.2.2 r seen).2.1⟩
  have childCut (r) (seen : r ∈ body) : lo ≤ r.ordinalBefore ∧ r.ordinalBefore < hi := by
    rw [← second.1]
    exact ⟨(third.2.2 r seen).1, (third.2.2 r seen).2.1⟩
  have afterCut (r) (seen : r ∈ after) : hi ≤ r.ordinalBefore := by
    rw [← third.1]
    exact (lastFacts.2.2 r seen).1
  have rootLe : root ≤ lo := Nat.le_add_right _ _
  have loLe : lo ≤ hi := Nat.le_add_right _ _
  have allLater (r) (seen : r ∈ body ++ after) : lo ≤ r.ordinalBefore := by
    rcases List.mem_append.mp seen with inBody | inAfter
    · exact (childCut r inBody).1
    · exact Nat.le_trans loLe (afterCut r inAfter)
  have beforeChild (r) (seen : r ∈ pre ++ earlier) : r.ordinalBefore < lo := by
    rcases List.mem_append.mp seen with inPre | inEarlier
    · exact Nat.lt_of_lt_of_le (preCut r inPre) rootLe
    · exact (earlierCut r inEarlier).2
  have secondJoin : rows = (pre ++ earlier) ++ (body ++ after) := by
    rw [List.append_assoc]
    exact joined
  have overlap (i : Fin p) (x : Int) :
      (i, x) ∈ paid ↔ trailingOriginalScannedCoordinate earlier i x ∧
        trailingOriginalScannedCoordinate body i x := by
    exact (trailing_original_sibling_overlap_iff_actual_scans M source coins T K leaf base
      observed v j i x).trans (and_congr
        (original_exact_slice_has_exact_filtered_scans rows pre earlier (body ++ after)
          root lo i x joined preCut earlierCut allLater)
        (original_exact_slice_has_exact_filtered_scans rows (pre ++ earlier) body after
          lo hi i x secondJoin beforeChild childCut afterCut))
  have earlierScans := trailing_original_actual_scans_have_no_integer_gap M source coins lo
    (K - pre.length) toEntry
  have bodyScans := trailing_original_actual_scans_have_no_integer_gap M source coins hi
    (K - (pre ++ earlier).length) inChild
  let keep (i : Fin p) (a : Fin stripWidth) := decide ((i, (a.val : Int) + origin i) ∈ paid)
  have all (i : Fin p) : ∃ iv : TrailingOriginalRelativeInterval stripWidth,
      ∀ a : Fin stripWidth, keep i a = true ↔ trailingOriginalRelativeIntervalContains iv a := by
    apply trailing_original_gap_free_finite_mask_has_endpoints stripWidth (keep i)
    intro a b k keepA keepB orderedA orderedB
    have foundA := (overlap i ((a.val : Int) + origin i)).mp (of_decide_eq_true keepA)
    have foundB := (overlap i ((b.val : Int) + origin i)).mp (of_decide_eq_true keepB)
    have lowOrder : (a.val : Int) + origin i ≤ (k.val : Int) + origin i := by omega
    have highOrder : (k.val : Int) + origin i ≤ (b.val : Int) + origin i := by omega
    change decide ((i, (k.val : Int) + origin i) ∈ paid) = true
    apply decide_eq_true
    exact (overlap i ((k.val : Int) + origin i)).mpr
      ⟨(earlierScans i).2 _ _ _ foundA.1 foundB.1 lowOrder highOrder,
        (bodyScans i).2 _ _ _ foundA.2 foundB.2 lowOrder highOrder⟩
  let intervals (i : Fin p) := Classical.choose (all i)
  refine ⟨intervals, ?_⟩
  intro i a
  have atOffset := Classical.choose_spec (all i) a
  constructor
  · intro present
    exact atOffset.mp (decide_eq_true present)
  · intro inside
    exact of_decide_eq_true (atOffset.mpr inside)

end TwoTapes.TrailingInput
