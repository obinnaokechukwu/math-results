module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalQuietWorkSegment
public import WindowTexUnitFiveRecordReplay
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The first five paid bank reads of the same actual installed split
program. The physical table's writes depend on the actual command,
but its read branch does not (the mounted reader's dummy is never
used to issue a physical write). The native literal five-record replay
identifies the retained words, and each paid reader row moves the B
head exactly as that same finite table. The fifth paid row enters
the actual report-due control, without yet publishing any report. -/
theorem texActualUnitMountedSplitFiveReadsMaterial
    {q u a b v k g : Nat}
    (T : Table q a b) (zero returned : Fin q) (highA : Fin a→Bool)
    (E : TexUnitRecordState b ≃ Fin u) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (dummy : TexUnitExternalCommand k g)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (virtualNext : Fin v→OriginalPaperParallelAction k (Fin g)→(Fin 5→Fin b)→Fin v)
    (returnMode : Fin v→Fin u)
    (seed : Configuration u a b) (initial : Fin 5→Fin b)
    (entry : seed.state=texUnitReadMode E 0 initial)
    (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let launch:=texUnitReadMode E 0 initial
    let base:=texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank:=texUnitMountedPreProgram E symbol putRecord dummy base
    let P:=texUnitSplitOriginalProgram T zero returned launch highA bank
    let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let table:=texUnitFiveRecordTable (a:=a) E symbol putRecord command
    let R:=run table seed
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let start : State:=⟨texTwoTapeOriginalConfig seed (.working (.inr (.inl (launch,ctrl)))) ordinal coin,cursor,latch⟩
    let stop : State:=⟨texTwoTapeOriginalConfig (R 5) (.working (.inr (.inr (.reportDue (R 5).state ctrl)))) ordinal coin,cursor,latch⟩
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 5 start=
      some (stop,texTwoTapeOriginalQuietReports R cursor ordinal 0 5) := by
  intro launch base bank P command table R State start stop
  let words:=fun i : Fin 5=>seed.tapeB (seed.headB+Int.ofNat i.val)
  let control:=fun t : Nat=>
    (if t=5 then .inr (.inr (.reportDue (R t).state ctrl))
      else .inr (.inl ((R t).state,ctrl)) : TexUnitSplitControl q u v k g)
  have replay:=texUnitFiveRecordReplay E symbol putRecord command seed initial entry
  have rows : ∀ t, 0≤t → t<0+5 →
      let x:=R t
      P.asks (control t) (texTwoTapeOriginalScan x)=false ∧
      P.workTick (control t) (texTwoTapeOriginalScan x) none=
        texTwoTapeOriginalRow (table x.state (x.tapeA x.headA) (x.tapeB x.headB))
          (fun _=>control (t+1)) none := by
    intro t _ ht x
    have live : t<5 := by omega
    let i : Fin 5:=⟨t,live⟩
    let mem:=texUnitReadMemory t initial words
    have state : x.state=texUnitReadMode E i mem := by
      have h:=congrArg (fun z : Configuration u a b=>z.state) (replay.1 t (by omega : t≤5))
      exact h
    have row:=texUnitMountedPreProgramReadRow E symbol putRecord dummy base x ctrl i mem state
    have readRow : bank.workTick (.inl (x.state,ctrl)) (texTwoTapeOriginalScan x) none=
        texTwoTapeOriginalRow
          (texUnitFiveRecordTable E symbol putRecord (fun _=>dummy) x.state (x.tapeA x.headA) (x.tapeB x.headB))
          (texUnitMountedReadNext (decide (i.val=4)) ctrl) none := row.2
    have same : texUnitFiveRecordTable E symbol putRecord (fun _=>dummy) x.state (x.tapeA x.headA) (x.tapeB x.headB)=
        table x.state (x.tapeA x.headA) (x.tapeB x.headB) := by
      unfold table
      rw [state]
      unfold texUnitReadMode texUnitFiveRecordTable
      rw [E.symm_apply_apply]
      dsimp only
      rw [dite_eq_left i.isLt, dite_eq_left i.isLt]
    have nonfinal : t≠5 := by omega
    have ctl : control t=.inr (.inl (x.state,ctrl)) := by
      unfold control
      rw [ite_eq_right nonfinal]
    rw [ctl]
    refine ⟨row.1,?_⟩
    let r:=table x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have nextState : r.state=(R (t+1)).state := rfl
    let w:=bank.workTick (.inl (x.state,ctrl)) (texTwoTapeOriginalScan x) none
    change (⟨texUnitSplitReembed returned w.control,w.write,w.move,w.reply⟩ :
      TwoTapes.StagedDecoder.Action 2 (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin k→Fin g))=_
    unfold w
    rw [readRow,same]
    change (⟨texUnitSplitReembed returned (texUnitMountedReadNext (decide (i.val=4)) ctrl r.state),
      (fun j=>if j=0 then Sum.inl r.writeA else Sum.inr r.writeB),
      (fun j=>texTwoTapeOriginalMotion (if j=0 then r.moveA else r.moveB)),none⟩ :
        TwoTapes.StagedDecoder.Action 2 (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin k→Fin g))=
      texTwoTapeOriginalRow r (fun _=>control (t+1)) none
    have next : texUnitSplitReembed returned (texUnitMountedReadNext (decide (i.val=4)) ctrl r.state)=control (t+1) := by
      rw [nextState]
      unfold texUnitMountedReadNext control
      by_cases h : t=4
      · have i4 : i.val=4 := h
        have done : t+1=5 := by omega
        have pick : decide (i.val=4)=true := decide_eq_true i4
        rw [pick,ite_eq_left done]; rfl
      · have i4 : i.val≠4 := h
        have notDone : t+1≠5 := by omega
        have pick : decide (i.val=4)=false := decide_eq_false i4
        rw [pick,ite_eq_right notDone]; rfl
    rw [next]
    rfl
  have read:=texTwoTapeOriginalQuietWorkSegment P table seed control source coins ordinal coin cursor latch 0 5 rows
  have ctl0 : control 0=.inr (.inl (launch,ctrl)) := by
    unfold control
    change Sum.inr (Sum.inl (seed.state,ctrl))=_
    rw [entry]
  have ctl5 : control 5=.inr (.inr (.reportDue (R 5).state ctrl)) := rfl
  change texUnitOriginalRunWork (originalPaperPreDriver P) source coins 5
    (⟨texTwoTapeOriginalConfig seed (.working (control 0)) ordinal coin,cursor,latch⟩ : State)=
      some (⟨texTwoTapeOriginalConfig (R 5) (.working (control 5)) ordinal coin,cursor,latch⟩,
        texTwoTapeOriginalQuietReports R cursor ordinal 0 5) at read
  rw [ctl0,ctl5] at read
  exact read

end TwoTapes.Physical.Preparation
