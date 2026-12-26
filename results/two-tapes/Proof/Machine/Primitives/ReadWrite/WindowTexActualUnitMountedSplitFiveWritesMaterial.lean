module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalQuietWorkSegment
public import WindowTexUnitFiveRecordReplay
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The five actual accepted-command writes on the same fixed split
program, returning to the already installed old return opcode with
the genuine retained-word virtual successor. For all five rows the
selected table is the actual five-record table of cmd, not the dummy
reader command. The final paid write changes only the finite control
tag into the original caller bank. No additional tick is inserted. -/
theorem texActualUnitMountedSplitFiveWritesMaterial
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
    (ordinal cursor : Nat) :
    let launch:=texUnitReadMode E 0 initial
    let base:=texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank:=texUnitMountedPreProgram E symbol putRecord dummy base
    let P:=texUnitSplitOriginalProgram T zero returned launch highA bank
    let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let table:=texUnitFiveRecordTable (a:=a) E symbol putRecord command
    let R:=run table seed
    let words:=fun i : Fin 5=>seed.tapeB (seed.headB+Int.ofNat i.val)
    let v':=virtualNext ctrl cmd words
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let start : State:=⟨texTwoTapeOriginalConfig (R 5) (.working (.inr (.inr (.writing (R 5).state ctrl cmd)))) (ordinal+1) 0,
      cursor+1,some ⟨cursor,cmd⟩⟩
    let stop : State:=⟨texTwoTapeOriginalConfig (R 10) (.working (.inl (returned,v'))) (ordinal+1) 0,
      cursor+1,some ⟨cursor,cmd⟩⟩
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 5 start=
      some (stop,texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5) ∧
    (R 10).headA=seed.headA ∧ (R 10).headB=seed.headB ∧ (R 10).tapeA=seed.tapeA ∧
    (R 10).tapeB=texUnitWrittenTape (texUnitSingleRoundRecord symbol putRecord command)
      (words 2) seed.headB seed.tapeB 5 := by
  intro launch base bank P command table R words v' State start stop
  let control:=fun t : Nat=>
    (if t=10 then .inl (returned,v')
      else .inr (.inr (.writing (R t).state ctrl cmd)) : TexUnitSplitControl q u v k g)
  have replay:=texUnitFiveRecordReplay E symbol putRecord command seed initial entry
  have motion (m : TwoTapes.Physical.Motion) : texUnitMotionToOriginal m=texTwoTapeOriginalMotion m := by
    cases m <;> rfl
  have rows : ∀ t, 5≤t → t<5+5 →
      let x:=R t
      P.asks (control t) (texTwoTapeOriginalScan x)=false ∧
      P.workTick (control t) (texTwoTapeOriginalScan x) none=
        texTwoTapeOriginalRow (table x.state (x.tapeA x.headA) (x.tapeB x.headB))
          (fun _=>control (t+1)) none := by
    intro t low hi x
    let j:=t-5
    have jt : 5+j=t := by dsimp [j]; omega
    have live : j<5 := by dsimp [j]; omega
    let i : Fin 5:=⟨j,live⟩
    have state : x.state=texUnitWriteMode E i words := by
      have h:=congrArg (fun z : Configuration u a b=>z.state) (replay.2.1 j (by omega : j≤5))
      change (R (5+j)).state=(if h : j<5 then texUnitWriteMode E ⟨j,h⟩ words else texUnitReturned E) at h
      rw [jt,dite_eq_left live] at h
      exact h
    have active : t≠10 := by omega
    have ctl : control t=.inr (.inr (.writing x.state ctrl cmd)) := by
      unfold control
      rw [ite_eq_right active]
    rw [ctl]
    refine ⟨rfl,?_⟩
    let r:=table x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have nextState : r.state=(R (t+1)).state := rfl
    have close : texUnitSplitReembed returned
        (.inr (texUnitOriginalCloseControl E virtualNext returnMode x.state ctrl cmd (.writing r.state ctrl cmd)))=
        control (t+1) := by
      unfold texUnitOriginalCloseControl
      rw [state]
      unfold texUnitWriteMode
      rw [E.symm_apply_apply]
      dsimp only
      by_cases last : t=9
      · have d : t+1=10 := by omega
        have at9 : 5+i.val=9 := by change 5+j=9; omega
        have finish : r.state=texUnitReturned E := by
          rw [nextState,d]
          exact replay.2.2.2.1
        rw [ite_eq_left (show 5+i.val=9 ∧ r.state=texUnitReturned E from ⟨at9,finish⟩)]
        unfold control
        rw [ite_eq_left d]
        rfl
      · have at9 : 5+i.val≠9 := by change 5+j≠9; omega
        have d : t+1≠10 := by omega
        rw [ite_eq_right (fun h : 5+i.val=9 ∧ r.state=texUnitReturned E=>at9 h.1)]
        unfold control
        rw [ite_eq_right d,nextState]
        rfl
    change (⟨texUnitSplitReembed returned
        (.inr (texUnitOriginalCloseControl E virtualNext returnMode x.state ctrl cmd (.writing r.state ctrl cmd))),
        (fun j=>if j=0 then Sum.inl r.writeA else Sum.inr r.writeB),
        (fun j=>if j=0 then texUnitMotionToOriginal r.moveA else texUnitMotionToOriginal r.moveB),none⟩ :
        TwoTapes.StagedDecoder.Action 2 (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin k→Fin g))=_
    rw [close]
    have moves : (fun j : Fin 2=>if j=0 then texUnitMotionToOriginal r.moveA else texUnitMotionToOriginal r.moveB)=
        (fun j=>texTwoTapeOriginalMotion (if j=0 then r.moveA else r.moveB)) := by
      funext j
      by_cases h : j=0
      · rw [ite_eq_left h,ite_eq_left h,motion]
      · rw [ite_eq_right h,ite_eq_right h,motion]
    rw [moves]
    rfl
  have writes:=texTwoTapeOriginalQuietWorkSegment P table seed control source coins (ordinal+1) 0 (cursor+1)
    (some ⟨cursor,cmd⟩) 5 5 rows
  have ctl5 : control 5=.inr (.inr (.writing (R 5).state ctrl cmd)) := rfl
  have ctl10 : control 10=.inl (returned,v') := rfl
  change texUnitOriginalRunWork (originalPaperPreDriver P) source coins 5
    (⟨texTwoTapeOriginalConfig (R 5) (.working (control 5)) (ordinal+1) 0,cursor+1,some ⟨cursor,cmd⟩⟩ : State)=
      some (⟨texTwoTapeOriginalConfig (R 10) (.working (control 10)) (ordinal+1) 0,cursor+1,some ⟨cursor,cmd⟩⟩,
        texTwoTapeOriginalQuietReports R (cursor+1) (ordinal+1) 5 5) at writes
  rw [ctl5,ctl10] at writes
  have ending:=replay.2.1 5 (by decide)
  refine ⟨writes,replay.2.2.2.2.1,replay.2.2.2.2.2,?_,?_⟩
  · have eq := congrArg (fun z : Configuration u a b=>z.tapeA) ending
    exact eq
  · exact congrArg (fun z : Configuration u a b=>z.tapeB) ending

end TwoTapes.Physical.Preparation
