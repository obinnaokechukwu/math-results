module

public import TrailingOriginalPaperPhysicalOrdinaryReferenceActions
public import TrailingOriginalPaperPhysicalPortTerminalDummy

@[expose] public section

/-! From the literal canonical command prefix to an ordinary fixed
finite parallel action word, with the protected last dummy. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

def originalPaperScheduleOfFiniteActionWord {κ U : Nat} {Γ : Type}
    (word : Fin U → OriginalPaperParallelAction κ Γ) :
    CommandSchedule (OriginalPaperParallelAction κ Γ) :=
  fun i => if h : i < U then some (word ⟨i,h⟩) else none

/-- Actual physical work success through a named number of ordinary
pre-reports, for any fixed ordinary action word. -/
def OriginalPaperOrdinaryActionWorkSuccess
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction κ Γ)) (stream : Nat → Bool)
    (initial : ReplayState p Q Sym) (reports offset budget : Nat) : Prop :=
  ∃ fuel finish rows,
    runTrailingSerialToReply (originalPaperOrdinaryLiteralPreDriver M)
      actions stream reports fuel offset (originalPaperOrdinaryLiteralStart initial) =
      some (finish,rows) ∧
    originalPaperPhysicalWorkClock rows ≤ budget

/-- Only the first r actual parallel actions can affect the true
deterministic virtual reference state after r moves. -/
theorem original_paper_literal_parallel_reference_prefix_eq
    {κ : Nat} {Γ : Type}
    (left right : CommandSchedule (OriginalPaperParallelAction κ Γ)) (coins : CoinTable)
    (r n : Nat) (initial : ReplayState κ Unit Γ) (within : initial.header.ordinal + n ≤ r)
    (same : ∀ i, i < r → left i = right i) :
    decode (originalPaperLiteralParallelVirtualMachine κ Γ) left coins n initial =
      decode (originalPaperLiteralParallelVirtualMachine κ Γ) right coins n initial := by
  let M := originalPaperLiteralParallelVirtualMachine κ Γ
  have stepEq (x : ReplayState κ Unit Γ) (under : x.header.ordinal < r) :
      decodeStep M left coins x = decodeStep M right coins x := by
    unfold decodeStep
    rw [same _ under]
  have nextOrdinal {x y : ReplayState κ Unit Γ} {out : Option Unit}
      (going : decodeStep M right coins x = some (y,out)) :
      y.header.ordinal = x.header.ordinal + 1 := by
    unfold decodeStep at going
    obtain ⟨cmd,_command,reach⟩ := Option.bind_eq_some_iff.mp going
    obtain ⟨scan,_scanned,won⟩ := Option.bind_eq_some_iff.mp reach
    have state : advance M coins x cmd scan = (y,out) := Option.some.inj won
    exact (congrArg (fun out => out.1.header.ordinal) state).symm
  change decode M left coins n initial = decode M right coins n initial
  induction n generalizing initial with
  | zero => rfl
  | succ q ih =>
      have inTime : initial.header.ordinal < r := by omega
      simp only [decode, stepEq initial inTime]
      cases taking : decodeStep M right coins initial with
      | none => rfl
      | some pair =>
          obtain ⟨next,reply⟩ := pair
          have nextTime := nextOrdinal taking
          have still : next.header.ordinal + q ≤ r := by omega
          change (decode M left coins q next).bind
              (fun (finish,rows) => some (finish,reply::rows)) =
            (decode M right coins q next).bind
              (fun (finish,rows) => some (finish,reply::rows))
          rw [ih next still]

private theorem paper_ordinary_compiled_runs_eq
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ))
    (right : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (m fuel offset : Nat) (positive : 0 < m) (stream : Nat → Bool)
    (same : ∀ i, i < m → originalPaperCompiledPreSource encode virtualBlank source i = right i) :
    runTrailingSerialToReply (originalPaperOrdinaryLiteralPreDriver M)
      (originalPaperCompiledPreSource encode virtualBlank source) stream (m+1) fuel offset
      (originalPaperOrdinaryLiteralStart initial) =
    runTrailingSerialToReply (originalPaperOrdinaryLiteralPreDriver M)
      right stream (m+1) fuel offset (originalPaperOrdinaryLiteralStart initial) := by
  let lifted := originalPaperOrdinaryHold (κ := κ) (Γ := Γ) none initial
  have normZero : lifted.header.ordinal = 0 := zero
  have start : originalPaperOrdinaryLiteralStart (κ := κ) (Γ := Γ) initial =
      originalPaperPhysicalRawStart lifted := by
    unfold originalPaperOrdinaryLiteralStart originalPaperPhysicalRawStart
      lifted originalPaperOrdinaryHold originalPaperPhysicalLift
    rfl
  rw [original_paper_ordinary_literal_pre_driver_eq M, start]
  exact original_paper_physical_raw_serial_prefix_noninterference
    (originalPaperOrdinaryPreProgram M) encode virtualBlank source right stream m fuel offset positive
    lifted normZero same

/-- A literal finite ordinary source realizing the same supplied
prefix has exactly the same physical work tail through all raw m+1
pre-reports, not just the same correctness of an early report. -/
theorem original_paper_ordinary_action_work_iff_compiled_prefix
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ))
    (right : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (m offset budget : Nat) (positive : 0 < m) (stream : Nat → Bool)
    (same : ∀ i, i < m → originalPaperCompiledPreSource encode virtualBlank source i = right i) :
    OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source stream initial m offset budget ↔
    OriginalPaperOrdinaryActionWorkSuccess M right stream initial (m+1) offset budget := by
  have runs (fuel : Nat) := paper_ordinary_compiled_runs_eq M encode virtualBlank
    source right initial zero m fuel offset positive stream same
  unfold OriginalPaperOrdinaryPhysicalWorkSuccess OriginalPaperOrdinaryActionWorkSuccess
  constructor
  · rintro ⟨fuel,finish,rows,actual,clock⟩
    exact ⟨fuel,finish,rows,(runs fuel).symm.trans actual,clock⟩
  · rintro ⟨fuel,finish,rows,actual,clock⟩
    exact ⟨fuel,finish,rows,(runs fuel).trans actual,clock⟩

/-- For the ordinary genuine report at index r>0, matching a compiled
source on positions below r suffices on the same bits and finite cap.
This includes the unread trailing dummy when r≤T. -/
theorem original_paper_ordinary_compiled_pre_report_prefix_eq
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ))
    (right : CommandSchedule (OriginalPaperParallelAction κ Γ))
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (r L : Nat) (positive : 0 < r) (stream : Nat → Bool)
    (same : ∀ i, i < r → originalPaperCompiledPreSource encode virtualBlank source i = right i) :
    OriginalPaperOrdinaryPreReportEvent M virtualBlank
      (originalPaperCompiledPreSource encode virtualBlank source) initial r L stream ↔
    OriginalPaperOrdinaryPreReportEvent M virtualBlank right initial r L stream := by
  have virtualZero : (originalVirtualStoreBlank (κ := κ) virtualBlank).header.ordinal = 0 := rfl
  have virtualFits : (originalVirtualStoreBlank (κ := κ) virtualBlank).header.ordinal + r ≤ r :=
    Nat.le_of_eq ((congrArg (fun a => a + r) virtualZero).trans (Nat.zero_add r))
  have virtual := original_paper_literal_parallel_reference_prefix_eq
    (originalPaperCompiledPreSource encode virtualBlank source) right
    (fun _ _ => false) r r (originalVirtualStoreBlank (κ := κ) virtualBlank)
    virtualFits same
  have run := paper_ordinary_compiled_runs_eq M encode virtualBlank
    source right initial zero r L 0 positive stream same
  have real :
      trailingSerialLiteralAbsoluteReplyAtCap (originalPaperOrdinaryLiteralPreDriver M)
        (originalPaperCompiledPreSource encode virtualBlank source) stream r L
        (originalPaperOrdinaryLiteralStart initial) =
      trailingSerialLiteralAbsoluteReplyAtCap (originalPaperOrdinaryLiteralPreDriver M)
        right stream r L (originalPaperOrdinaryLiteralStart initial) := by
    unfold trailingSerialLiteralAbsoluteReplyAtCap
    rw [run]
  unfold OriginalPaperOrdinaryPreReportEvent
  rw [virtual, real]

/-- One fixed ordinary word of T+1 parallel actions represents the
original supplied T-action canonical prefix. Its final action is a
fixed stationary dummy; every original selection d<T uses report
d+1 of this word at its same cap and on the same physical bits. -/
theorem original_paper_ordinary_fixed_finite_word_support
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (T : Nat)
    (supplied : ∀ i, i < T → (source i).isSome = true) :
    ∃ word : Fin (T+1) → OriginalPaperParallelAction κ Γ,
      (word ⟨T,Nat.lt_succ_self T⟩ = fun _ => (virtualBlank,.stay)) ∧
      (∀ i, i < T → originalPaperCompiledPreSource encode virtualBlank source i =
        originalPaperScheduleOfFiniteActionWord word i) ∧
      ∀ d, d < T → ∀ L stream,
        OriginalPaperOrdinaryRawReferenceEvent M encode virtualBlank source initial d L stream ↔
        OriginalPaperOrdinaryPreReportEvent M virtualBlank
          (originalPaperScheduleOfFiniteActionWord word) initial (d+1) L stream := by
  let actions := originalPaperCompiledPreSource encode virtualBlank source
  let dummy : OriginalPaperParallelAction κ Γ := fun _ => (virtualBlank,.stay)
  let word : Fin (T+1) → OriginalPaperParallelAction κ Γ := fun i =>
    if i.val = T then dummy else (actions i.val).getD dummy
  have fixed (i : Nat) (iT : i < T) :
      actions i = originalPaperScheduleOfFiniteActionWord word i := by
    have iU : i < T+1 := Nat.lt_succ_of_lt iT
    have iNe : i ≠ T := Nat.ne_of_lt iT
    have present : (actions i).isSome = true := by
      cases command : source i with
      | none =>
          have impossible := supplied i iT
          rw [command] at impossible
          cases impossible
      | some cmd =>
          simp only [actions, originalPaperCompiledPreSource, command,
            Option.map_some, Option.isSome_some]
    change actions i = originalPaperScheduleOfFiniteActionWord word i
    cases selected : actions i with
    | none =>
        rw [selected] at present
        cases present
    | some action =>
        simp only [originalPaperScheduleOfFiniteActionWord, dite_eq_left iU, word,
          ite_eq_right iNe, selected, Option.getD_some]
  refine ⟨word, ?_, fixed, ?_⟩
  · simp only [word, ite_true, dummy]
  · intro d inside L stream
    refine (original_paper_ordinary_canonical_report_iff_pre_report
      M encode virtualBlank source initial d L stream).trans ?_
    apply original_paper_ordinary_compiled_pre_report_prefix_eq
      M encode virtualBlank source (originalPaperScheduleOfFiniteActionWord word)
      initial zero (d+1) L (Nat.zero_lt_succ d) stream
    intro i before
    exact fixed i (Nat.lt_of_lt_of_le before (Nat.succ_le_of_lt inside))

end TwoTapes.TrailingInput
