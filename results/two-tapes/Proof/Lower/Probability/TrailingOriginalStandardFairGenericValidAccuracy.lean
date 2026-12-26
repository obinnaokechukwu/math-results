module

public import TrailingOriginalGenericValidStoreSchedule
public import TrailingOriginalStandardFairGenericTrailingCaps
public import TrailingOriginalPaperVirtualCanonicalSelectedTruth

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- All-valid-word whole-reply correctness in the genuine lag model,
on the actual deterministic logical reply to every scheduled command. -/
def OriginalTrailingStandardStoreAccuracy
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (initial : ReplayState p Q Sym) (accuracy : ℝ≥0∞) : Prop :=
  ∀ T (source : CommandSchedule (StoreTuple κ)),
    OriginalTrailingValidStoreSchedule source T →
    ∀ d cmd, d < T → source d = some cmd →
      accuracy ≤ originalOrdinaryStandardFair {bits | ∃ L,
        pureSerialObservedCorrectEvent M
          ⟨source,d,trailingInitial initial,fun i =>
            originalVirtualStoreLogicalReply (cmd i)
              (originalTrailingStoreStackAt source i d)⟩ L bits}

/-- Exactly the actual logical selected reply and scheduled command on the valid canonical word. -/
theorem original_trailing_canonical_selected_logical_reply
    {κ half H r N : Nat}
    (T unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (timeFits : N+N ≤ T)
    (sample : LabelTreeSample half (Fin κ → Fin r) H)
    (words : Fin κ → Fin N → Bool)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (k : Fin (childWidth (2 * half) H (4 * ((2 * half) * unit)) v.1 / 64)) :
    let q := (2 * half) * unit
    let width := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * width
    let d := trailingSelectedAbsoluteOrdinal lo q (width / 64) k
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * q)
    let source := paperBinaryStoreCommands N T words query
    d < T ∧ ∃ cmd, source d = some cmd ∧
      (fun i => originalVirtualStoreLogicalReply (cmd i)
        (originalTrailingStoreStackAt source i d)) =
      sourceTrueSelectedTuple q (width / 64) query N lo (fun i => List.ofFn (words i)) k := by
  intro q width lo d query source
  have leafPos : 0 < 4 * q := Nat.mul_pos (by decide) (Nat.mul_pos hb unitPos)
  have nPos : 0 < N := by
    rw [← queryWidth]
    exact Nat.mul_pos (Nat.pow_pos hb) leafPos
  have extent : (4 * q) * (2 * half) ^ H = N := (Nat.mul_comm _ _).trans queryWidth
  have valid : OriginalTrailingValidStoreSchedule source T :=
    original_trailing_canonical_schedule_valid T unit sample words nPos leafPos extent swing
  obtain ⟨cmd,report,cmdEq,refEq,truth⟩ :=
    original_paper_virtual_canonical_selected_truth (fun x : Bool => x)
      (by decide) false false T unit unitPos hb swing leafDiv queryWidth timeFits
      sample words (fun _ _ => false) v j k
  have inside : d < T := by
    apply Nat.lt_of_not_ge
    intro outside
    have sourceCmdEq : source d=some cmd := cmdEq
    rw [valid.2.1 d outside] at sourceCmdEq
    cases sourceCmdEq
  obtain ⟨old,next,cmd',report',rows,_old,cmdEq',_step,actual,scan,logical⟩ :=
    original_paper_virtual_canonical_single_report (fun x : Bool => x) (by decide)
      false false T unit sample words (fun _ _ => false) nPos leafPos extent swing d inside
  have command : cmd' = cmd := Option.some.inj (cmdEq'.symm.trans cmdEq)
  have ref : (decode (originalVirtualStoreMachine (fun x : Bool => x) false)
      source (fun _ _ => false) (d+1) (originalVirtualStoreBlank (κ := κ) false)).bind
      (fun out => scannedSymbols out.1) = some report' := by
    rw [actual]
    exact scan
  have output : report' = report := Option.some.inj (ref.symm.trans refEq)
  rw [command,output] at logical
  have exactTuple :
      (fun i => originalVirtualStoreLogicalReply (cmd i)
        (originalTrailingStoreStackAt source i d)) =
      sourceTrueSelectedTuple q (width / 64) query N lo (fun i => List.ofFn (words i)) k := by
    calc
      _ = (fun i => originalVirtualStoreLogicalReply (cmd i)
          (originalPaperWordStackAt words query i d)) := by
        funext i
        rw [original_trailing_canonical_stack_eq T words query i d (Nat.le_of_lt inside)]
      _ = originalVirtualStoreReportReply (fun x : Bool => x) cmd report := logical.symm
      _ = _ := truth
  exact ⟨inside,cmd,cmdEq,exactTuple⟩

/-- For the exact canonical supported word, the fixed-word accuracy
premise gives the actual true sampled all-pop reply mass. Every pop
and test used by that word is legal by the genuine stack invariant. -/
theorem original_trailing_standard_accuracy_selected
    {p κ half H r N : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (initial : ReplayState p Q Sym) (accuracy : ℝ≥0∞)
    (correct : OriginalTrailingStandardStoreAccuracy M initial accuracy)
    (T unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (timeFits : N+N ≤ T)
    (sample : LabelTreeSample half (Fin κ → Fin r) H)
    (words : Fin κ → Fin N → Bool)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (k : Fin (childWidth (2 * half) H (4 * ((2 * half) * unit)) v.1 / 64)) :
    let q := (2 * half) * unit
    let width := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * width
    let d := trailingSelectedAbsoluteOrdinal lo q (width / 64) k
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * q)
    let source := paperBinaryStoreCommands N T words query
    accuracy ≤ originalOrdinaryStandardFair {bits | ∃ L,
      pureSerialObservedCorrectEvent M
        ⟨source,d,trailingInitial initial,
          sourceTrueSelectedTuple q (width / 64) query N lo (fun i => List.ofFn (words i)) k⟩ L bits} := by
  intro q width lo d query source
  have leafPos : 0 < 4*q := Nat.mul_pos (by decide) (Nat.mul_pos hb unitPos)
  have nPos : 0 < N := by
    rw [← queryWidth]
    exact Nat.mul_pos (Nat.pow_pos hb) leafPos
  have extent : (4*q) * (2*half)^H = N := (Nat.mul_comm _ _).trans queryWidth
  have valid : OriginalTrailingValidStoreSchedule source T :=
    original_trailing_canonical_schedule_valid T unit sample words nPos leafPos extent swing
  obtain ⟨inside,cmd,cmdEq,exactTuple⟩ := original_trailing_canonical_selected_logical_reply
    T unit unitPos hb swing leafDiv queryWidth timeFits sample words v j k
  have paid := correct T source valid d cmd inside cmdEq
  rw [exactTuple] at paid
  exact paid

end TwoTapes.TrailingInput
