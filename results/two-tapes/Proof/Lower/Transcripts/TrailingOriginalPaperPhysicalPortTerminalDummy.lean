module

public import TrailingOriginalPaperPhysicalPortWorkBudget

@[expose] public section

/-! The actual raw pre driver cannot read the closing action before
returning its closing whole report. Both complete chronological
first-cut traces and timeouts are preserved. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

private theorem paper_raw_ready_cursor
    {p κ : Nat} {Q Sym Γ : Type} {source : CommandSchedule (StoreTuple κ)}
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym} {q : Q}
    (paired : OriginalPaperPhysicalPortLink source raw store)
    (ready : raw.work.header.control = .inputReady q) :
    raw.cursor = store.work.header.ordinal := by
  have phased := paired.phase
  cases hs : store.work.header.control with
  | boot _s => simp only [originalPaperPhysicalPortPhaseRelation, ready, hs] at phased
  | inputReady _s =>
      simp only [originalPaperPhysicalPortPhaseRelation, ready, hs] at phased
      exact phased.2.2.1
  | working _s _cmd => simp only [originalPaperPhysicalPortPhaseRelation, ready, hs] at phased

private theorem paper_raw_attempt_independent_of_source
    {p κ : Nat} {Q Sym Γ : Type} (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (left right : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (raw : OriginalPaperPhysicalRawState p κ Q Sym Γ) :
    trailingAttemptsCoin (originalPaperPreDriver program) left raw =
      trailingAttemptsCoin (originalPaperPreDriver program) right raw := by
  cases read : scannedSymbols raw.work with
  | none => simp only [trailingAttemptsCoin, read]
  | some xs =>
    cases control : raw.work.header.control with
    | working q =>
        cases request : program.asks q xs <;>
          simp [trailingAttemptsCoin, read, originalPaperPreDriver, control,
            originalPaperPortCoinRequest, request]
    | inputReady q =>
        simp only [trailingAttemptsCoin, read, originalPaperPreDriver, control]
        cases checkedConsult left raw.cursor raw.work.header.ordinal <;>
          cases checkedConsult right raw.cursor raw.work.header.ordinal <;> rfl

private theorem paper_raw_before_cut_step_agrees
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (dummy : Γ) (source : CommandSchedule (StoreTuple κ))
    (right : CommandSchedule (OriginalPaperParallelAction κ Γ)) (m : Nat)
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (paired : OriginalPaperPhysicalPortLink source raw store)
    (before : store.work.header.ordinal < m)
    (same : ∀ i, i < m → originalPaperCompiledPreSource encode dummy source i = right i)
    (b : Bool) :
    trailingStep (originalPaperPreDriver program) (originalPaperCompiledPreSource encode dummy source)
      (fun _ _ => b) raw = trailingStep (originalPaperPreDriver program) right (fun _ _ => b) raw := by
  have sameSample (xs : Fin p → Sym) :
      collectTrailingSample (originalPaperPreDriver program)
          (originalPaperCompiledPreSource encode dummy source) (fun _ _ => b) raw xs =
        collectTrailingSample (originalPaperPreDriver program) right (fun _ _ => b) raw xs := by
    cases control : raw.work.header.control with
    | working q =>
        cases request : program.asks q xs <;>
          simp [collectTrailingSample, originalPaperPreDriver, control,
            originalPaperPortCoinRequest, request]
    | inputReady q =>
        have legal : raw.cursor < m := (paper_raw_ready_cursor paired control).symm ▸ before
        have consult :
            checkedConsult (originalPaperCompiledPreSource encode dummy source)
                raw.cursor raw.work.header.ordinal =
              checkedConsult right raw.cursor raw.work.header.ordinal := by
          unfold checkedConsult
          rw [same raw.cursor legal]
        simp only [collectTrailingSample, originalPaperPreDriver, control, consult]
  cases scan : scannedSymbols raw.work with
  | none => simp [trailingStep, scan]
  | some xs => simp [trailingStep, scan, sameSample xs]

/-- Complete chronological raw first cut at m+1 reports reads only
the first m genuine actions, including on paths with a capped timeout. -/
theorem original_paper_physical_raw_serial_prefix_noninterference
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (dummy : Γ) (source : CommandSchedule (StoreTuple κ))
    (right : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (stream : Nat → Bool) (m fuel offset : Nat) (positive : 0 < m)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (same : ∀ i, i < m → originalPaperCompiledPreSource encode dummy source i = right i) :
    runTrailingSerialToReply (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) stream (m+1) fuel offset
      (originalPaperPhysicalRawStart initial) =
    runTrailingSerialToReply (originalPaperPreDriver program) right stream (m+1) fuel offset
      (originalPaperPhysicalRawStart initial) := by
  let R := originalPaperPreDriver program
  let A := originalPaperStorePreAdapter program encode dummy
  let left := originalPaperCompiledPreSource encode dummy source
  have prove (remaining atBit : Nat)
      (raw : OriginalPaperPhysicalRawState p κ Q Sym Γ)
      (store : OriginalPaperPhysicalStoreState p κ Q Sym)
      (paired : OriginalPaperPhysicalPortLink source raw store) :
      runTrailingSerialToReply R left stream (m+1) remaining atBit raw =
        runTrailingSerialToReply R right stream (m+1) remaining atBit raw := by
    induction remaining generalizing atBit raw store with
    | zero => rfl
    | succ f ih =>
      by_cases hit : raw.work.header.ordinal = m+1
      · simp only [runTrailingSerialToReply, ite_eq_left hit]
      · by_cases early : raw.work.header.ordinal < m+1
        · have storeEarly : store.work.header.ordinal < m :=
            (original_paper_physical_port_cut_tests paired m positive).2.mp early
          have asks :
              trailingAttemptsCoin R left raw = trailingAttemptsCoin R right raw :=
            paper_raw_attempt_independent_of_source program left right raw
          have keep (b : Bool) (i : Nat) :
              (match trailingStep R left (fun _ _ => b) raw with
               | none => none
               | some (next,row) =>
                 (runTrailingSerialToReply R left stream (m+1) f i next).map
                   (fun out : OriginalPaperPhysicalRawState p κ Q Sym Γ ×
                       List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)) =>
                     (out.1,row :: out.2))) =
              (match trailingStep R right (fun _ _ => b) raw with
               | none => none
               | some (next,row) =>
                 (runTrailingSerialToReply R right stream (m+1) f i next).map
                   (fun out : OriginalPaperPhysicalRawState p κ Q Sym Γ ×
                       List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)) =>
                     (out.1,row :: out.2))) := by
            have steps : trailingStep R left (fun _ _ => b) raw =
                trailingStep R right (fun _ _ => b) raw :=
              paper_raw_before_cut_step_agrees program encode dummy source right m paired storeEarly same b
            cases exactRaw : trailingStep R left (fun _ _ => b) raw with
            | none =>
                have exactRight : trailingStep R right (fun _ _ => b) raw = none :=
                  steps.symm.trans exactRaw
                rw [exactRight]
            | some observed =>
                obtain ⟨next,row⟩ := observed
                have exactRight : trailingStep R right (fun _ _ => b) raw = some (next,row) :=
                  steps.symm.trans exactRaw
                have available : (trailingStep R left (fun _ _ => b) raw).isSome =
                    (trailingStep A source (fun _ _ => b) store).isSome :=
                  original_paper_physical_port_same_step_availability program encode dummy source paired b
                cases exactStore : trailingStep A source (fun _ _ => b) store with
                | none =>
                    have impossible : true = false :=
                      (congrArg Option.isSome exactRaw).symm.trans
                        (available.trans (congrArg Option.isSome exactStore))
                    cases impossible
                | some actual =>
                    obtain ⟨storeNext,storeRow⟩ := actual
                    have linked := original_paper_physical_port_paired_step program encode dummy source
                      paired b exactRaw exactStore
                    have later := ih i next storeNext linked.next
                    rw [exactRight]
                    exact congrArg (fun out : OriginalPaperPhysicalRawOutcome p κ Q Sym Γ =>
                      out.map (fun y => (y.1,row :: y.2))) later
          simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_left early, ← asks]
          have kept := keep
            (if trailingAttemptsCoin R left raw then stream atBit else false)
            (if trailingAttemptsCoin R left raw then atBit+1 else atBit)
          generalize leftShape : trailingStep R left
            (fun _ _ => if trailingAttemptsCoin R left raw then stream atBit else false)
            raw = lo at kept ⊢
          generalize rightShape : trailingStep R right
            (fun _ _ => if trailingAttemptsCoin R left raw then stream atBit else false)
            raw = ro at kept ⊢
          cases lo with
          | none =>
              cases ro with
              | none => exact kept
              | some r =>
                  obtain ⟨_,_⟩ := r
                  exact kept
          | some l =>
              obtain ⟨_,_⟩ := l
              cases ro with
              | none => exact kept
              | some r =>
                  obtain ⟨_,_⟩ := r
                  exact kept
        · simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_right early]
  exact prove fuel offset (originalPaperPhysicalRawStart initial)
    (originalPaperPhysicalStoreStart (κ := κ) initial)
    (original_paper_physical_port_start_link source initial zero)

/-- A fixed dummy at action m is genuinely outside the paid first
m+1 raw reports. This is equality of the run, not just equality of
answer types, so the same timeout work and report trace remain. -/
theorem original_paper_physical_terminal_dummy_ignored
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (dummy : Γ) (source : CommandSchedule (StoreTuple κ))
    (last : OriginalPaperParallelAction κ Γ) (stream : Nat → Bool)
    (m fuel offset : Nat) (positive : 0 < m)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0) :
    let commands := originalPaperCompiledPreSource encode dummy source
    let extended : CommandSchedule (OriginalPaperParallelAction κ Γ) :=
      fun i => if i = m then some last else commands i
    runTrailingSerialToReply (originalPaperPreDriver program) commands stream (m+1) fuel offset
      (originalPaperPhysicalRawStart initial) =
    runTrailingSerialToReply (originalPaperPreDriver program) extended stream (m+1) fuel offset
      (originalPaperPhysicalRawStart initial) := by
  intro commands extended
  apply original_paper_physical_raw_serial_prefix_noninterference program encode dummy source
    extended stream m fuel offset positive initial zero
  intro i below
  have notLast : i ≠ m := Nat.ne_of_lt below
  simp only [extended, ite_eq_right notLast, commands]

end TwoTapes.TrailingInput
