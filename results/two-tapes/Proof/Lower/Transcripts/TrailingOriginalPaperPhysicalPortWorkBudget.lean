module

public import TrailingOriginalPaperPhysicalPortSerialCoupling
public import TrailingSerialTailCharge

@[expose] public section

/-! Exact work budget of the literal physical pre driver. No finite
completion or probability law is assumed. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

abbrev originalPaperPhysicalRawStart {p κ : Nat} {Q Sym Γ : Type}
    (start : ReplayState p Q Sym) : OriginalPaperPhysicalRawState p κ Q Sym Γ :=
  trailingInitial (Cmd := OriginalPaperParallelAction κ Γ)
    (originalPaperPhysicalLift OriginalPaperPreDriverPhase.working start)

abbrev originalPaperPhysicalStoreStart {p κ : Nat} {Q Sym : Type}
    (start : ReplayState p Q Sym) : OriginalPaperPhysicalStoreState p κ Q Sym :=
  trailingInitial (Cmd := StoreTuple κ)
    (originalPaperPhysicalLift OriginalPaperStorePortPhase.boot start)

/-- The work clock excludes exactly the stationary input-intake rows
in the actual raw trace. It is not a second run. -/
def originalPaperPhysicalWorkClock {p : Nat} {Cmd Reply : Type} :
    List (TrailingReport p Cmd Reply) → Nat
  | [] => 0
  | r :: rest => (if r.consulted.isSome then 0 else 1) + originalPaperPhysicalWorkClock rest

def OriginalPaperPhysicalWorkSuccess
    {p κ : Nat} {Q Sym Γ : Type} (program : OriginalPaperPreWorkProgram p κ Q Sym Γ)
    (encode : Bool → Γ) (dummy : Γ) (source : CommandSchedule (StoreTuple κ))
    (stream : Nat → Bool) (start : ReplayState p Q Sym) (m offset budget : Nat) : Prop :=
  ∃ fuel finish reports,
    runTrailingSerialToReply (originalPaperPreDriver program)
      (originalPaperCompiledPreSource encode dummy source) stream (m+1) fuel offset
      (originalPaperPhysicalRawStart start) = some (finish, reports) ∧
    originalPaperPhysicalWorkClock reports ≤ budget

private theorem paper_port_work_plus_intakes
    {p : Nat} {Cmd Reply : Type} (rs : List (TrailingReport p Cmd Reply)) :
    rs.length = originalPaperPhysicalRawIntakes rs + originalPaperPhysicalWorkClock rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      change rest.length + 1 =
        ((if r.consulted.isSome then 1 else 0) + originalPaperPhysicalRawIntakes rest) +
          ((if r.consulted.isSome then 0 else 1) + originalPaperPhysicalWorkClock rest)
      cases r.consulted.isSome <;> (simp; omega)

private theorem paper_port_count_after_raw
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ)) (m : Nat)
    {rawEnd : OriginalPaperPhysicalRawState p κ Q Sym Γ}
    {rs : List (TrailingReport p (OriginalPaperParallelAction κ Γ) (Fin κ → Γ))}
    {result : OriginalPaperPhysicalStoreOutcome p κ Q Sym}
    (pair : originalPaperPhysicalSerialRelation encode source m 0 (some (rawEnd,rs)) result) :
    result.isSome = true ∧ originalPaperPhysicalRawIntakes rs = m := by
  cases result with
  | none => exact False.elim pair
  | some obs =>
      obtain ⟨storeEnd,ss⟩ := obs
      have count : 0 + originalPaperPhysicalRawIntakes rs = m := pair.2.2.2.1
      exact ⟨rfl, by simpa only [Nat.zero_add] using count⟩

private theorem paper_port_count_after_store
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (source : CommandSchedule (StoreTuple κ)) (m : Nat)
    {result : OriginalPaperPhysicalRawOutcome p κ Q Sym Γ}
    {storeEnd : OriginalPaperPhysicalStoreState p κ Q Sym}
    {ss : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (pair : originalPaperPhysicalSerialRelation encode source m 0 result (some (storeEnd,ss))) :
    ∃ rawEnd rs, result = some (rawEnd,rs) ∧ originalPaperPhysicalRawIntakes rs = m := by
  cases result with
  | none => exact False.elim pair
  | some obs =>
      obtain ⟨rawEnd,rs⟩ := obs
      have count : 0 + originalPaperPhysicalRawIntakes rs = m := pair.2.2.2.1
      exact ⟨rawEnd, rs, rfl, by simpa only [Nat.zero_add] using count⟩

/-- The actual store first-cut evaluator cannot have returned before
its m intake rows, regardless of the chosen bit stream. -/
theorem original_paper_physical_port_before_intakes_times_out
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (start : ReplayState p Q Sym) (zero : start.header.ordinal = 0)
    (m offset fuel : Nat) (positive : 0 < m) (before : fuel < m) :
    runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
      source stream m fuel offset (originalPaperPhysicalStoreStart start) = none := by
  let s := originalPaperPhysicalStoreStart (κ := κ) start
  let r := originalPaperPhysicalRawStart (κ := κ) (Γ := Γ) start
  let R := originalPaperPreDriver program
  let S := originalPaperStorePreAdapter program encode dummy
  let src := originalPaperCompiledPreSource encode dummy source
  have paired : originalPaperPhysicalSerialRelation encode source m 0
      (runTrailingSerialToReply R src stream (m+1) fuel offset r)
      (runTrailingSerialToReply S source stream m fuel offset s) :=
    original_paper_physical_port_serial_coupling program encode dummy source stream start zero
      m positive fuel offset
  change runTrailingSerialToReply S source stream m fuel offset s = none
  cases actual : runTrailingSerialToReply S source stream m fuel offset s with
  | none => rfl
  | some out =>
      obtain ⟨sEnd,ss⟩ := out
      rw [actual] at paired
      obtain ⟨rEnd,rs,retained,count⟩ := paper_port_count_after_store encode source m paired
      have enough : rs.length ≤ fuel := (trailing_serial_completion_exact_cost R src stream (m+1)
        fuel offset r (rEnd,rs) retained).1
      have work := paper_port_work_plus_intakes rs
      exfalso
      omega

/-- Exact success at store fuel m+j is equivalent to some actual raw
first-cut completion with at most j non-intake work rows. Incomplete
streams stay incomplete in both meanings. -/
theorem original_paper_physical_port_exact_work_budget
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (stream : Nat → Bool)
    (start : ReplayState p Q Sym) (zero : start.header.ordinal = 0)
    (m offset budget : Nat) (positive : 0 < m) :
    (runTrailingSerialToReply (originalPaperStorePreAdapter program encode dummy)
      source stream m (m+budget) offset (originalPaperPhysicalStoreStart start)).isSome = true ↔
        OriginalPaperPhysicalWorkSuccess program encode dummy source stream start m offset budget := by
  let s := originalPaperPhysicalStoreStart (κ := κ) start
  let r := originalPaperPhysicalRawStart (κ := κ) (Γ := Γ) start
  let R := originalPaperPreDriver program
  let S := originalPaperStorePreAdapter program encode dummy
  let src := originalPaperCompiledPreSource encode dummy source
  have paired (fuel : Nat) : originalPaperPhysicalSerialRelation encode source m 0
      (runTrailingSerialToReply R src stream (m+1) fuel offset r)
      (runTrailingSerialToReply S source stream m fuel offset s) :=
    original_paper_physical_port_serial_coupling program encode dummy source stream start zero
      m positive fuel offset
  change (runTrailingSerialToReply S source stream m (m+budget) offset s).isSome = true ↔
    ∃ fuel finish reports, runTrailingSerialToReply R src stream (m+1) fuel offset r =
      some (finish,reports) ∧ originalPaperPhysicalWorkClock reports ≤ budget
  constructor
  · intro returns
    cases actual : runTrailingSerialToReply S source stream m (m+budget) offset s with
    | none =>
        have notSome : false = true := (congrArg Option.isSome actual).symm.trans returns
        cases notSome
    | some out =>
        obtain ⟨sEnd,ss⟩ := out
        have relation := paired (m+budget)
        rw [actual] at relation
        obtain ⟨rEnd,rs,retained,count⟩ := paper_port_count_after_store encode source m relation
        have enough : rs.length ≤ m+budget := (trailing_serial_completion_exact_cost R src stream (m+1)
          (m+budget) offset r (rEnd,rs) retained).1
        have work := paper_port_work_plus_intakes rs
        exact ⟨m+budget, rEnd, rs, retained, by omega⟩
  · rintro ⟨fuel, rEnd, rs, observed, workEnough⟩
    have relation := paired fuel
    rw [observed] at relation
    have count := (paper_port_count_after_raw encode source m relation).2
    have length := paper_port_work_plus_intakes rs
    have fits : rs.length ≤ m+budget := by omega
    have exactFuel := (trailing_serial_completion_exact_cost R src stream (m+1)
      fuel offset r (rEnd,rs) observed).2
    have retained := trailing_serial_fixed_cut_absolute_window_completion R src stream stream (m+1)
      rs.length (m+budget) offset r (rEnd,rs) fits (fun _ _ _ => rfl) exactFuel
    have fixed := paired (m+budget)
    rw [retained] at fixed
    exact (paper_port_count_after_raw encode source m fixed).1

end TwoTapes.TrailingInput
