module

public import TrailingOriginalPaperPhysicalPortPairedStep
public import TrailingOriginalPaperPhysicalPortAttemptPair
public import TrailingAttemptSerial

@[expose] public section

/-! Actual chronological first-cut coupling on the two p-work ports.
Timeout is absence of a result on both original runners. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

def originalPaperPhysicalRawIntakes {p : Nat} {Cmd Reply : Type} :
    List (TrailingReport p Cmd Reply) → Nat
  | [] => 0
  | report :: rest => (if report.consulted.isSome then 1 else 0) +
      originalPaperPhysicalRawIntakes rest

inductive OriginalPaperPhysicalReplyTrace {p κ : Nat} {Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ)) :
    List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)) →
    List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)) → Prop where
  | nil : OriginalPaperPhysicalReplyTrace encode source [] []
  | cons
      {r : TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)}
      {s : TrailingReport p (StoreTuple κ) (Fin κ → Bool)}
      {rs : List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ))}
      {ss : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
      (same : ∀ y, s.reply = some y →
        ∃ command : StoreTuple κ, ∃ seen : Fin κ → Γ,
          source s.ordinalBefore = some command ∧
          r.ordinalBefore = s.ordinalBefore + 1 ∧ r.reply = some seen ∧
          y = originalVirtualStoreReportReply encode command seen)
      (tail : OriginalPaperPhysicalReplyTrace encode source rs ss) :
      OriginalPaperPhysicalReplyTrace encode source (r :: rs) (s :: ss)

abbrev OriginalPaperPhysicalRawOutcome (p κ : Nat) (Q Sym Γ : Type) :=
  AttemptOutcome p (OriginalPaperPreDriverPhase Q) (OriginalPaperParallelAction κ Γ) Sym (Fin κ → Γ)

abbrev OriginalPaperPhysicalStoreOutcome (p κ : Nat) (Q Sym : Type) :=
  AttemptOutcome p (OriginalPaperStorePortPhase Q κ) (StoreTuple κ) Sym (Fin κ → Bool)

def originalPaperPhysicalSerialRelation
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ)) (m intakeStart : Nat) :
    OriginalPaperPhysicalRawOutcome p κ Q Sym Γ →
    OriginalPaperPhysicalStoreOutcome p κ Q Sym → Prop
  | none, none => True
  | some (raw,rs), some (store,ss) =>
      OriginalPaperPhysicalPortLink source raw store ∧
        store.work.header.ordinal = m ∧ raw.cursor = m ∧
        intakeStart + originalPaperPhysicalRawIntakes rs = m ∧ rs.length = ss.length ∧
        OriginalPaperPhysicalReplyTrace encode source rs ss
  | _, _ => False

private theorem paper_port_serial_at
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ)) (m : Nat)
    {raw : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store : OriginalPaperPhysicalStoreState p κ Q Sym}
    (pair : OriginalPaperPhysicalPortLink source raw store)
    (hit : store.work.header.ordinal = m) (cursor : raw.cursor = m) :
    originalPaperPhysicalSerialRelation encode source m raw.cursor
      (some (raw, [])) (some (store, [])) := by
  exact ⟨pair, hit, cursor, cursor, rfl, .nil⟩

private theorem paper_port_serial_prepend
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ)) (m : Nat)
    {raw rawNext : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {store storeNext : OriginalPaperPhysicalStoreState p κ Q Sym}
    {r : TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ)}
    {s : TrailingReport p (StoreTuple κ) (Fin κ → Bool)}
    (row : OriginalPaperPhysicalPortRowLink encode source raw rawNext store storeNext r s)
    (a : OriginalPaperPhysicalRawOutcome p κ Q Sym Γ)
    (b : OriginalPaperPhysicalStoreOutcome p κ Q Sym)
    (later : originalPaperPhysicalSerialRelation encode source m rawNext.cursor a b) :
    originalPaperPhysicalSerialRelation encode source m raw.cursor
      (a.map (fun x => (x.1,r :: x.2))) (b.map (fun x => (x.1,s :: x.2))) := by
  cases a with
  | none =>
    cases b with
    | none => exact True.intro
    | some v => exact False.elim later
  | some u =>
    cases b with
    | none => exact False.elim later
    | some v =>
      obtain ⟨rawEnd,rs⟩ := u
      obtain ⟨storeEnd,ss⟩ := v
      obtain ⟨endLink, hit, finalCursor, tally, length, trace⟩ := later
      refine ⟨endLink, hit, finalCursor, ?_, congrArg Nat.succ length, .cons row.converted trace⟩
      change raw.cursor + ((if r.consulted.isSome then 1 else 0) +
        originalPaperPhysicalRawIntakes rs) = m
      calc
        _ = rawNext.cursor + originalPaperPhysicalRawIntakes rs := by rw [row.billedIntake, Nat.add_assoc]
        _ = m := tally

private theorem paper_port_serial_exact
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (m : Nat) (positive : 0 < m) (fuel offset : Nat)
    (raw : OriginalPaperPhysicalRawState p κ Q Sym Γ)
    (store : OriginalPaperPhysicalStoreState p κ Q Sym)
    (pair : OriginalPaperPhysicalPortLink source raw store)
    (atEnd : store.work.header.ordinal = m → raw.cursor = m) :
    originalPaperPhysicalSerialRelation encode source m raw.cursor
      (runTrailingSerialToReply (originalPaperPreDriver program)
        (originalPaperCompiledPreSource encode dummy source) stream (m+1) fuel offset raw)
      (runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
        source stream m fuel offset store) := by
  let R := originalPaperPreDriver program
  let S := originalPaperStorePreAdapter program encode dummy
  let sR := originalPaperCompiledPreSource encode dummy source
  change originalPaperPhysicalSerialRelation encode source m raw.cursor
    (runTrailingSerialToReply R sR stream (m+1) fuel offset raw)
    (runTrailingSerialToReply S source stream m fuel offset store)
  induction fuel generalizing offset raw store with
  | zero =>
      have cuts := original_paper_physical_port_cut_tests pair m positive
      by_cases hit : store.work.header.ordinal = m
      · have hitR := cuts.1.mpr hit
        simp only [runTrailingSerialToReply, ite_eq_left hit, ite_eq_left hitR]
        exact paper_port_serial_at encode source m pair hit (atEnd hit)
      · have hitR : raw.work.header.ordinal ≠ m + 1 := fun h => hit (cuts.1.mp h)
        simp only [runTrailingSerialToReply, ite_eq_right hit, ite_eq_right hitR]
        exact True.intro
  | succ k ih =>
      have cuts := original_paper_physical_port_cut_tests pair m positive
      by_cases hit : store.work.header.ordinal = m
      · have hitR := cuts.1.mpr hit
        simp only [runTrailingSerialToReply, ite_eq_left hit, ite_eq_left hitR]
        exact paper_port_serial_at encode source m pair hit (atEnd hit)
      · have hitR : raw.work.header.ordinal ≠ m + 1 := fun h => hit (cuts.1.mp h)
        by_cases before : store.work.header.ordinal < m
        · have beforeR := cuts.2.mpr before
          have attempt : trailingAttemptsCoin R sR raw = trailingAttemptsCoin S source store :=
            original_paper_physical_port_same_attempt program encode dummy source pair
          have followPair (bit : Bool) (nextOffset : Nat) :
              originalPaperPhysicalSerialRelation encode source m raw.cursor
                (match trailingStep R sR (fun _ _ => bit) raw with
                  | none => none
                  | some (u,r) => (runTrailingSerialToReply R sR stream (m+1) k nextOffset u).map
                      (fun x => (x.1,r :: x.2)))
                (match trailingStep S source (fun _ _ => bit) store with
                  | none => none
                  | some (u,s) => (runTrailingSerialToReply S source stream m k nextOffset u).map
                      (fun x => (x.1,s :: x.2))) := by
            cases stepS : trailingStep S source (fun _ _ => bit) store with
            | none =>
              cases stepR : trailingStep R sR (fun _ _ => bit) raw with
              | none => exact True.intro
              | some r =>
                have same : (trailingStep R sR (fun _ _ => bit) raw).isSome =
                    (trailingStep S source (fun _ _ => bit) store).isSome :=
                  original_paper_physical_port_same_step_availability program encode dummy source pair bit
                have bad : true = false :=
                  (congrArg Option.isSome stepR).symm.trans
                    (same.trans (congrArg Option.isSome stepS))
                cases bad
            | some storeStep =>
              cases stepR : trailingStep R sR (fun _ _ => bit) raw with
              | none =>
                have same : (trailingStep R sR (fun _ _ => bit) raw).isSome =
                    (trailingStep S source (fun _ _ => bit) store).isSome :=
                  original_paper_physical_port_same_step_availability program encode dummy source pair bit
                have bad : false = true :=
                  (congrArg Option.isSome stepR).symm.trans
                    (same.trans (congrArg Option.isSome stepS))
                cases bad
              | some rawStep =>
                obtain ⟨rawNext,rr⟩ := rawStep
                obtain ⟨storeNext,sr⟩ := storeStep
                have row := original_paper_physical_port_paired_step program encode dummy source pair bit stepR stepS
                have later := ih nextOffset rawNext storeNext row.next (row.firstArrival m before)
                exact paper_port_serial_prepend encode source m row _ _ later
          cases asked : trailingAttemptsCoin S source store with
          | false =>
              simp only [runTrailingSerialToReply, ite_eq_right hitR, ite_eq_right hit,
                ite_eq_left beforeR, ite_eq_left before, attempt, asked, Bool.false_eq_true, ite_false]
              have hFollow := followPair false offset
              generalize rawShape : trailingStep R sR (fun _ _ => false) raw = rawOutcome at hFollow ⊢
              generalize storeShape : trailingStep S source (fun _ _ => false) store = storeOutcome at hFollow ⊢
              cases rawOutcome with
              | none =>
                  cases storeOutcome with
                  | none => exact hFollow
                  | some s =>
                      obtain ⟨_,_⟩ := s
                      exact hFollow
              | some r =>
                  obtain ⟨_,_⟩ := r
                  cases storeOutcome with
                  | none => exact hFollow
                  | some s =>
                      obtain ⟨_,_⟩ := s
                      exact hFollow
          | true =>
              simp only [runTrailingSerialToReply, ite_eq_right hitR, ite_eq_right hit,
                ite_eq_left beforeR, ite_eq_left before, attempt, asked, ite_true]
              have hFollow := followPair (stream offset) (offset+1)
              generalize rawShape : trailingStep R sR (fun _ _ => stream offset) raw = rawOutcome at hFollow ⊢
              generalize storeShape : trailingStep S source (fun _ _ => stream offset) store = storeOutcome at hFollow ⊢
              cases rawOutcome with
              | none =>
                  cases storeOutcome with
                  | none => exact hFollow
                  | some s =>
                      obtain ⟨_,_⟩ := s
                      exact hFollow
              | some r =>
                  obtain ⟨_,_⟩ := r
                  cases storeOutcome with
                  | none => exact hFollow
                  | some s =>
                      obtain ⟨_,_⟩ := s
                      exact hFollow
        · have beforeR : ¬ raw.work.header.ordinal < m+1 := fun h => before (cuts.2.mp h)
          simp only [runTrailingSerialToReply, ite_eq_right hitR, ite_eq_right hit,
            ite_eq_right beforeR, ite_eq_right before]
          exact True.intro

/-- Same chronological first-cut execution from the literal lifted
start. If successful, the m stationary intakes and shifted one-report
conversion are on those exact two actual report lists. -/
theorem original_paper_physical_port_serial_coupling
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (start : ReplayState p Q Sym) (zero : start.header.ordinal = 0)
    (m : Nat) (positive : 0 < m) (fuel offset : Nat) :
    let raw := trailingInitial (Cmd := OriginalPaperParallelAction κ Γ)
      (originalPaperPhysicalLift OriginalPaperPreDriverPhase.working start)
    let store := trailingInitial (Cmd := StoreTuple κ)
      (originalPaperPhysicalLift OriginalPaperStorePortPhase.boot start)
    originalPaperPhysicalSerialRelation encode source m 0
      (runTrailingSerialToReply (originalPaperPreDriver program)
        (originalPaperCompiledPreSource encode dummy source) stream (m+1) fuel offset raw)
      (runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
        source stream m fuel offset store) := by
  intro raw store
  have pair : OriginalPaperPhysicalPortLink source raw store :=
    original_paper_physical_port_start_link source start zero
  have atEnd : store.work.header.ordinal = m → raw.cursor = m := by
    intro hit
    change start.header.ordinal = m at hit
    omega
  exact paper_port_serial_exact program encode dummy source stream m positive fuel offset raw store pair atEnd

end TwoTapes.TrailingInput
