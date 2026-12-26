module

public import TrailingOriginalPaperPhysicalOrdinaryFiniteWordSupport
public import FairPrefixMaskTabulate
public import FairPrefixMaskEventsCore

@[expose] public section

/-! Literal actual ordinary report caps and work caps as finite
original prefix masks. No product probability or new event is assumed. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder FairPrefixMasks

private theorem original_ordinary_mask_of_prefix_locality
    (n : Nat) (P : (Nat → Bool) → Prop)
    (locality : ∀ x y : Nat → Bool, (∀ j, j < n → x j = y j) → (P x ↔ P y)) :
    ∃ mask : Mask n, ∀ x, maskEventPred mask x ↔ P x := by
  classical
  let bit : (Nat → Bool) → Bool := fun x => if P x then true else false
  have bitLocal : ∀ x y, (∀ j, j < n → x j = y j) → bit x = bit y := by
    intro x y same
    have h := locality x y same
    by_cases live : P x
    · exact (ite_eq_left live).trans (ite_eq_left (h.mp live)).symm
    · have notY : ¬ P y := fun yes => live (h.mpr yes)
      exact (ite_eq_right live).trans (ite_eq_right notY).symm
  refine ⟨tabulatePrefix n bit, ?_⟩
  intro stream
  change eval (tabulatePrefix n bit) stream 0 = true ↔ P stream
  rw [eval_tabulatePrefix_of_locality n bit stream bitLocal]
  by_cases live : P stream <;> simp [bit,live]

private theorem original_ordinary_serial_zero_offset_prefix
    {p : Nat} {Q Cmd Sym Report : Type}
    (M : TrailingMachine p Q Cmd Sym Report) (source : CommandSchedule Cmd)
    (x y : Nat → Bool) (cut fuel : Nat) (initial : TrailingState p Q Sym Cmd)
    (agree : ∀ j, j < fuel → x j = y j) :
    runTrailingSerialToReply M source x cut fuel 0 initial =
      runTrailingSerialToReply M source y cut fuel 0 initial := by
  apply Option.ext
  intro out
  constructor
  · intro seen
    exact trailing_serial_fixed_cut_absolute_window_completion M source x y
      cut fuel fuel 0 initial out (Nat.le_refl fuel)
      (fun j _ inside => agree j (by simpa only [Nat.zero_add] using inside)) seen
  · intro seen
    exact trailing_serial_fixed_cut_absolute_window_completion M source y x
      cut fuel fuel 0 initial out (Nat.le_refl fuel)
      (fun j _ inside => (agree j (by simpa only [Nat.zero_add] using inside)).symm) seen

/-- The actual whole ordinary pre-report event at a fixed cap is an
exact finite mask of the original coin stream at that cap. -/
theorem original_ordinary_pre_report_cap_mask
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (r L : Nat) :
    ∃ mask : Mask L, ∀ x,
      maskEventPred mask x ↔ OriginalPaperOrdinaryPreReportEvent M virtualBlank actions initial r L x := by
  apply original_ordinary_mask_of_prefix_locality
  intro x y agree
  unfold OriginalPaperOrdinaryPreReportEvent
  rw [trailing_serial_literal_absolute_reply_prefix (originalPaperOrdinaryLiteralPreDriver M)
    actions x y r L (originalPaperOrdinaryLiteralStart initial) agree]

/-- A real exact ordinary report, once completed at its designated
cap, is retained at every larger cap on the same original stream. -/
theorem original_ordinary_pre_report_cap_mono
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (r L K : Nat) (ordered : L ≤ K) (stream : Nat → Bool) :
    OriginalPaperOrdinaryPreReportEvent M virtualBlank actions initial r L stream →
      OriginalPaperOrdinaryPreReportEvent M virtualBlank actions initial r K stream := by
  rintro ⟨answer,virtual,actual⟩
  refine ⟨answer,virtual,?_⟩
  exact trailing_serial_literal_absolute_reply_window (originalPaperOrdinaryLiteralPreDriver M)
    actions stream stream r L K (originalPaperOrdinaryLiteralStart initial)
    ordered (fun _ _ => rfl) actual

/-- The existing exact work clock gives the finite timeout mask for
an actual supplied compiled schedule through its original m actions.
Its mask depth is the exact m+k serial cap with coin offset zero. -/
theorem original_ordinary_physical_work_timeout_mask
    {p arity : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple arity)) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (m k : Nat) (positive : 0 < m) :
    ∃ mask : Mask (m+k), ∀ x, maskEventPred mask x ↔
      ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source x initial m 0 k := by
  let lift := originalPaperOrdinaryHold (κ := arity) (Γ := Γ) none initial
  have zeroNorm : lift.header.ordinal = 0 := zero
  let program := originalPaperOrdinaryPreProgram M
  let adapter := originalPaperStorePreAdapter program encode virtualBlank
  let start := originalPaperPhysicalStoreStart (κ := arity) lift
  have exactAt (x : Nat → Bool) :
      OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source x initial m 0 k ↔
        (runTrailingSerialToReply adapter source x m (m+k) 0 start).isSome = true :=
    (original_paper_ordinary_work_success_iff_normalized M encode virtualBlank
      source x initial m 0 k).trans
      ((original_paper_physical_port_exact_work_budget program encode virtualBlank
        source x lift zeroNorm m 0 k positive).symm)
  apply original_ordinary_mask_of_prefix_locality
  intro x y same
  have prefixEq := original_ordinary_serial_zero_offset_prefix adapter source x y m (m+k) start same
  have okEq :
      (runTrailingSerialToReply adapter source x m (m+k) 0 start).isSome =
        (runTrailingSerialToReply adapter source y m (m+k) 0 start).isSome :=
    congrArg Option.isSome prefixEq
  have icap :
      (runTrailingSerialToReply adapter source x m (m+k) 0 start).isSome = true ↔
        (runTrailingSerialToReply adapter source y m (m+k) 0 start).isSome = true := by
    rw [okEq]
  exact not_congr ((exactAt x).trans (icap.trans (exactAt y).symm))

/-- There is one genuine fixed ordinary finite word representing the
supplied prefix, before choosing any work cap. Every cap mask describes
its own original raw physical work event, not another input. -/
theorem original_ordinary_fixed_word_timeout_masks
    {p arity : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ) (virtualBlank : Γ)
    (source : CommandSchedule (StoreTuple arity)) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (T : Nat) (positive : 0 < T)
    (supplied : ∀ i, i < T → (source i).isSome = true) :
    ∃ word : Fin (T+1) → OriginalPaperParallelAction arity Γ,
      (word ⟨T, Nat.lt_succ_self T⟩ = fun _ => (virtualBlank,.stay)) ∧
      (∀ i, i < T → originalPaperCompiledPreSource encode virtualBlank source i =
        originalPaperScheduleOfFiniteActionWord word i) ∧
      ∀ k, ∃ mask : Mask (T+k), ∀ x, maskEventPred mask x ↔
        ¬ OriginalPaperOrdinaryActionWorkSuccess M
          (originalPaperScheduleOfFiniteActionWord word) x initial (T+1) 0 k := by
  obtain ⟨word, dummy, prefixEq, _report⟩ :=
    original_paper_ordinary_fixed_finite_word_support M encode virtualBlank source initial zero T supplied
  refine ⟨word,dummy,prefixEq,?_⟩
  intro k
  obtain ⟨mask, event⟩ :=
    original_ordinary_physical_work_timeout_mask M encode virtualBlank source initial zero T k positive
  exact ⟨mask, fun x => (event x).trans
    (not_congr (original_paper_ordinary_action_work_iff_compiled_prefix M encode virtualBlank
      source (originalPaperScheduleOfFiniteActionWord word) initial zero T 0 k positive x prefixEq))⟩

/-- Actual integer work success increases with the permitted number
of true work rows, keeping the original completed trace witness. -/
theorem original_ordinary_action_work_success_mono
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (x : Nat → Bool) (initial : ReplayState p Q Sym) (reports offset k K : Nat) (h : k ≤ K) :
    OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k →
      OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset K := by
  rintro ⟨fuel, ending, rows, actual, work⟩
  exact ⟨fuel,ending,rows,actual,Nat.le_trans work h⟩

end TwoTapes.TrailingInput
