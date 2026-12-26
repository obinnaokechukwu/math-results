module

public import TrailingOriginalPaperPhysicalPortSerialCoupling
public import TrailingOriginalPaperSerialReplyClock
public import TrailingSerialLiteralAbsoluteReplyWindow

@[expose] public section

/-! The actual store port's designated old-ordinal reply is the
conversion of the one shifted raw report, at equal chronological
fuel. Both sides use the pre-existing literal selector and preserve
failure as failure. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

private theorem paper_port_reply_trace_witness
    {p κ : Nat} {Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ))
    {rs : List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ))}
    {ss : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (trace : OriginalPaperPhysicalReplyTrace encode source rs ss)
    (report : TrailingReport p (StoreTuple κ) (Fin κ → Bool))
    (y : Fin κ → Bool) (says : report.reply = some y) (member : report ∈ ss) :
    ∃ raw ∈ rs, ∃ command : StoreTuple κ, ∃ seen : Fin κ → Γ,
      source report.ordinalBefore = some command ∧
      raw.ordinalBefore = report.ordinalBefore + 1 ∧ raw.reply = some seen ∧
      y = originalVirtualStoreReportReply encode command seen := by
  induction trace with
  | nil => cases member
  | @cons r s rs ss converted tail ih =>
      rcases List.mem_cons.mp member with here | there
      · subst report
        obtain ⟨command, seen, held, old, rawSays, output⟩ := converted y says
        exact ⟨r, List.mem_cons.mpr (Or.inl rfl), command, seen, held, old, rawSays, output⟩
      · obtain ⟨r', h, command, seen, held, old, rawSays, output⟩ := ih there
        exact ⟨r', List.mem_cons.mpr (Or.inr h), command, seen, held, old, rawSays, output⟩

/-- The external pre driver has one warmup report; its post-move
observation for store ordinal d is therefore raw old ordinal d+1.
This is equality of both actual optional designated answers, not
an error-complement conversion or a supplied relation on outcomes. -/
theorem original_paper_physical_port_designated_reply
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (start : ReplayState p Q Sym) (zero : start.header.ordinal = 0)
    (d K : Nat) :
    let raw := trailingInitial (Cmd := OriginalPaperParallelAction κ Γ)
      (originalPaperPhysicalLift OriginalPaperPreDriverPhase.working start)
    let store := trailingInitial (Cmd := StoreTuple κ)
      (originalPaperPhysicalLift OriginalPaperStorePortPhase.boot start)
    (trailingSerialLiteralAbsoluteReplyAtCap (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) stream (d+1) K raw).bind
      (fun seen => (source d).map
        (fun cmd => originalVirtualStoreReportReply encode cmd seen)) =
    trailingSerialLiteralAbsoluteReplyAtCap (originalPaperStorePreAdapter program encode dummy)
      source stream d K store := by
  intro raw store
  let R := originalPaperPreDriver program
  let S := originalPaperStorePreAdapter program encode dummy
  let src := originalPaperCompiledPreSource encode dummy source
  have paired {a : OriginalPaperPhysicalRawOutcome p κ Q Sym Γ}
      {b : OriginalPaperPhysicalStoreOutcome p κ Q Sym}
      (rawRan : runTrailingSerialToReply R src stream (d+1+1) K 0 raw = a)
      (storeRan : runTrailingSerialToReply S source stream (d+1) K 0 store = b) :
      originalPaperPhysicalSerialRelation encode source (d+1) 0 a b := by
    rw [← rawRan, ← storeRan]
    exact original_paper_physical_port_serial_coupling program encode dummy source stream start zero
      (d+1) (Nat.zero_lt_succ _) K 0
  change
    ((runTrailingSerialToReply R src stream (d+1+1) K 0 raw).bind
      (fun out => trailingAbsoluteReplyAt out.2 (d+1))).bind
      (fun seen => (source d).map
        (fun cmd => originalVirtualStoreReportReply encode cmd seen)) =
    (runTrailingSerialToReply S source stream (d+1) K 0 store).bind
      (fun out => trailingAbsoluteReplyAt out.2 d)
  cases rawRan : runTrailingSerialToReply R src stream (d+1+1) K 0 raw with
  | none =>
      cases sRan : runTrailingSerialToReply S source stream (d+1) K 0 store with
      | none => rfl
      | some out => exact False.elim (paired rawRan sRan)
  | some rawOut =>
      cases sRan : runTrailingSerialToReply S source stream (d+1) K 0 store with
      | none => exact False.elim (paired rawRan sRan)
      | some storeOut =>
          obtain ⟨rawEnd, rs⟩ := rawOut
          obtain ⟨storeEnd, ss⟩ := storeOut
          have related := paired rawRan sRan
          have trace : OriginalPaperPhysicalReplyTrace encode source rs ss := related.2.2.2.2.2
          have rawClock := original_paper_serial_actual_reply_clock R src stream (d+1+1) K 0 rawRan
          have storeClock := original_paper_serial_actual_reply_clock S source stream (d+1) K 0 sRan
          have storeZero : store.work.header.ordinal = 0 := zero
          have before : store.work.header.ordinal ≤ d := by
            rw [storeZero]
            exact Nat.zero_le _
          obtain ⟨y, picked⟩ := storeClock.complete d before (Nat.lt_succ_self _)
          obtain ⟨report, member, old, storeSays⟩ :=
            trailing_absolute_reply_lookup_has_report ss d picked
          obtain ⟨rawReport, rawMember, command, seen, held, shifted, rawSays, converted⟩ :=
            paper_port_reply_trace_witness encode source trace report y storeSays member
          have rawSelected := rawClock.selector rawReport rawMember seen rawSays
          rw [shifted, old] at rawSelected
          have realCommand : source d = some command := by
            rw [← old]
            exact held
          change (trailingAbsoluteReplyAt rs (d+1)).bind
            (fun observed => (source d).map
              (fun cmd => originalVirtualStoreReportReply encode cmd observed)) =
            trailingAbsoluteReplyAt ss d
          rw [rawSelected, picked]
          change (source d).map
            (fun cmd => originalVirtualStoreReportReply encode cmd seen) = some y
          rw [realCommand]
          exact congrArg some converted.symm

end TwoTapes.TrailingInput
