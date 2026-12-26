module

public import TrailingOriginalPaperPhysicalPortReferenceCertificate
public import TrailingOriginalSerialWholeTranscriptProbe
public import TrailingOriginalSelectedTranscriptOutcomeLaw

@[expose] public section

/-! Pointwise finite joint transport. Original raw reference successes
on one stream and cap imply the one genuine selected store outcome. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

theorem original_paper_canonical_whole_raw_implies_serial_outcome
    {p κ half H r N : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (stream : Nat → Bool) (K T unit : Nat)
    (positive : 0 < T) (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (covered : N + N ≤ T)
    (sample : LabelTreeSample half (Fin κ → Fin r) H) (words : Fin κ → Fin N → Bool) :
    let q := (2 * half) * unit
    let global := samplePopTable unit sample
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let store := trailingInitial (Cmd := StoreTuple κ)
      (originalPaperPhysicalLift OriginalPaperStorePortPhase.boot initial)
    (∀ d, d < T → originalPaperPhysicalRawReferenceReportABIEvent program encode blank blank
      source initial d K stream) →
    trailingOriginalSelectedOutcomeBit (b := 2 * half) (H := H) q words global
      (runTrailingSerialToReply (originalPaperStorePreAdapter program encode blank)
        source stream T K 0 store) = true := by
  classical
  intro q global source store hits
  let R := originalPaperPreDriver program
  let S := originalPaperStorePreAdapter program encode blank
  let raw := originalPaperPhysicalRawStart (κ := κ) (Γ := Γ) initial
  let action := originalPaperCompiledPreSource encode blank source
  let out := runTrailingSerialToReply S source stream T K 0 store
  let d := T - 1
  have hd : d < T := by
    dsimp [d]
    omega
  have atEnd : d + 1 = T := by
    dsimp [d]
    omega
  obtain ⟨expected,_reference,reported⟩ := hits d hd
  change trailingSerialLiteralAbsoluteReplyAtCap R action stream (d+1) K raw =
    some expected at reported
  unfold trailingSerialLiteralAbsoluteReplyAtCap at reported
  rw [atEnd] at reported
  obtain ⟨⟨rawEnd,rawRows⟩,ran,_selected⟩ := Option.bind_eq_some_iff.mp reported
  have paired := original_paper_physical_port_serial_coupling program encode blank
    source stream initial zero T positive K 0
  change originalPaperPhysicalSerialRelation encode source T 0
    (runTrailingSerialToReply R action stream (T+1) K 0 raw) out at paired
  have nonempty : out ≠ none := by
    intro empty
    rw [ran, empty] at paired
    exact paired
  have existsSome {α : Type} (x : Option α) (nonempty : x ≠ none) :
      ∃ y, x = some y := by
    cases x with
    | none => exact False.elim (nonempty rfl)
    | some y => exact ⟨y,rfl⟩
  obtain ⟨⟨last,rows⟩,output⟩ := existsSome out nonempty
  have observed : runTrailingSerialToReply S source stream T K 0 store = some (last,rows) := output
  change trailingOriginalSelectedOutcomeBit (b := 2 * half) (H := H) q words global out = true
  rw [output]
  change decide (∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
    let m := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
    let truth := sourceTrueSelectedTuple q (m / 64) (sourceLeafCommand global N (4 * q))
      N lo (fun i => List.ofFn (words i))
    ∀ k : Fin (m / 64), trailingAbsoluteReplyAt rows
      (trailingSelectedAbsoluteOrdinal lo q (m / 64) k) = some (truth k)) = true
  apply decide_eq_true
  intro v j
  let leaf := 4 * q
  let m := childWidth (2 * half) H leaf v.1
  let lo := parentStart (2 * half) H leaf N v + j.val * m
  let truth := sourceTrueSelectedTuple q (m / 64) (sourceLeafCommand global N leaf)
    N lo (fun i => List.ofFn (words i))
  change ∀ k : Fin (m / 64), trailingAbsoluteReplyAt rows
    (trailingSelectedAbsoluteOrdinal lo q (m / 64) k) = some (truth k)
  intro k
  let pick := trailingSelectedAbsoluteOrdinal lo q (m / 64) k
  have shifted : lo + m = N + (parentStart (2 * half) H leaf 0 v + j.val * m + m) := by
    unfold lo parentStart
    rw [Nat.zero_add]
    ac_rfl
  have childFit : lo + m ≤ T := by
    calc
      _ = N + (parentStart (2 * half) H leaf 0 v + j.val * m + m) := shifted
      _ ≤ N + ((2 * half) ^ H * leaf) :=
        Nat.add_le_add_left (actual_rate_child_end_fits_query leaf v j) N
      _ = N + N := congrArg (fun n : Nat => N + n) queryWidth
      _ ≤ T := covered
  have pickInside : pick < T :=
    trailing_selected_absolute_inside_covered_child lo m q T childFit k
  have earlier : store.work.header.ordinal ≤ pick := by
    change initial.header.ordinal ≤ pick
    rw [zero]
    exact Nat.zero_le _
  have moved : (trailingSerialLiteralAbsoluteReplyAtCap R action stream (pick+1) K raw).bind
      (fun reply => (source pick).map (fun cmd => originalVirtualStoreReportReply encode cmd reply)) =
      trailingSerialLiteralAbsoluteReplyAtCap S source stream pick K store :=
    original_paper_physical_port_designated_reply program encode blank source stream
      initial zero pick K
  have correct : (trailingSerialLiteralAbsoluteReplyAtCap R action stream (pick+1) K raw).bind
      (fun reply => (source pick).map (fun cmd => originalVirtualStoreReportReply encode cmd reply)) =
      some (truth k) :=
    original_paper_canonical_reference_report_abi_implies_selected_correct program encode
      distinct blank blank initial stream K T unit unitPos hb swing leafDiv queryWidth
      covered sample words v j k (hits pick pickInside)
  have selected : trailingSerialLiteralAbsoluteReplyAtCap S source stream pick K store =
      some (truth k) := moved.symm.trans correct
  obtain ⟨reply,seen,full⟩ :=
    trailing_original_serial_whole_probe_same_designated_reply S source stream pick T K
      ⟨earlier,pickInside⟩ observed
  exact full.trans (seen.symm.trans selected)

end TwoTapes.TrailingInput
