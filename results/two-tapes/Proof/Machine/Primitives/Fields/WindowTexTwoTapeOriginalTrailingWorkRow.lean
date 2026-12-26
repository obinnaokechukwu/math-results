module
public import WindowTexTwoTapeOriginalPhysicalWorkAdapter

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

theorem texTwoTapeOriginalScanReady {q a b : Nat} {Q : Type}
    (c : Configuration q a b) (ctrl : Q) (ordinal coin : Nat) :
    TwoTapes.StagedDecoder.scannedSymbols (texTwoTapeOriginalConfig c ctrl ordinal coin)=
      some (texTwoTapeOriginalScan c) := by
  let x := texTwoTapeOriginalConfig c ctrl ordinal coin
  have each := texTwoTapeOriginalScannedCells c ctrl ordinal coin
  have h : ∀ i, (x.tape (i,x.header.heads i)).isSome := by
    intro i
    rw [each i]
    rfl
  change TwoTapes.StagedDecoder.scannedSymbols x=_
  unfold TwoTapes.StagedDecoder.scannedSymbols
  rw [dite_eq_left h]
  apply congrArg some
  funext i
  exact Option.get_of_eq_some (h i) (each i)

/-- One actual original trailing-driver working tick, no consultation
or coin read. The selected work row is provided by the real mounted
control, and its physical state is computed by the actual table. -/
theorem texTwoTapeOriginalTrailingWorkRow {q a b k : Nat} {Q Γ : Type}
    (P : OriginalPaperPreWorkProgram 2 k Q (TexTwoTapeOriginalWord a b) Γ)
    (T : Table q a b) (c : Configuration q a b) (ctrl : Q)
    (next : Fin q → Q) (reply : Option (Fin k → Γ))
    (source : TwoTapes.StagedDecoder.CommandSchedule (OriginalPaperParallelAction k Γ))
    (coins : TwoTapes.StagedDecoder.CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k Γ)))
    (noCoin : P.asks ctrl (texTwoTapeOriginalScan c)=false)
    (selected : P.workTick ctrl (texTwoTapeOriginalScan c) none=
      texTwoTapeOriginalRow (T c.state (c.tapeA c.headA) (c.tapeB c.headB)) next reply) :
    let D := originalPaperPreDriver P
    let s : TrailingState 2 (OriginalPaperPreDriverPhase Q) (TexTwoTapeOriginalWord a b)
      (OriginalPaperParallelAction k Γ) :=
      ⟨texTwoTapeOriginalConfig c (.working ctrl) ordinal coin,cursor,latch⟩
    let y := step T c
    let liftNext := fun p => match reply with
      | none => OriginalPaperPreDriverPhase.working (next p)
      | some _ => OriginalPaperPreDriverPhase.inputReady (next p)
    trailingStep D source coins s=
      some (⟨texTwoTapeOriginalConfig y (liftNext y.state)
        (if reply.isSome then ordinal+1 else ordinal)
        (if reply.isSome then 0 else coin),cursor,latch⟩,
        ⟨cursor,texTwoTapeOriginalHeads c,ordinal,none,none,reply⟩) := by
  intro D s y liftNext
  have scanned : TwoTapes.StagedDecoder.scannedSymbols s.work=some (texTwoTapeOriginalScan c) :=
    texTwoTapeOriginalScanReady c (OriginalPaperPreDriverPhase.working ctrl) ordinal coin
  have sample : collectTrailingSample D source coins s (texTwoTapeOriginalScan c)=
      some ⟨none,none⟩ := by
    simp [collectTrailingSample,D,s,texTwoTapeOriginalConfig,
      originalPaperPreDriver,originalPaperPortCoinRequest,noCoin]
  let r := T c.state (c.tapeA c.headA) (c.tapeB c.headB)
  have actual : D.transition (.working ctrl) (latch.map (fun t => t.symbol))
      none (texTwoTapeOriginalScan c) none=
      ⟨texTwoTapeOriginalRow r liftNext reply,false⟩ := by
    change originalPaperPreWorkLift (P.workTick ctrl (texTwoTapeOriginalScan c) none)=_
    rw [selected]
    cases reply <;> rfl
  unfold trailingStep
  rw [scanned]
  simp only [Option.bind_eq_bind, Option.bind]
  rw [sample]
  let pack :=
    fun (result : TwoTapes.StagedDecoder.ReplayState 2 (OriginalPaperPreDriverPhase Q)
        (TexTwoTapeOriginalWord a b) × Option (Fin k → Γ)) (pos : Nat) =>
      some ((⟨result.1,pos,latch⟩ : TrailingState 2 (OriginalPaperPreDriverPhase Q)
          (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k Γ)),
        (⟨cursor,texTwoTapeOriginalHeads c,ordinal,none,none,result.2⟩ :
          TrailingReport 2 (OriginalPaperParallelAction k Γ) (Fin k → Γ)))
  let realize (act : TrailingAction 2 (OriginalPaperPreDriverPhase Q)
      (TexTwoTapeOriginalWord a b) (Fin k → Γ)) :=
    let F : TwoTapes.StagedDecoder.Machine 2 (OriginalPaperPreDriverPhase Q) Unit
        (TexTwoTapeOriginalWord a b) (Fin k → Γ) :=
      ⟨fun _ _ _ => false,fun _ _ _ _ => act.work⟩
    let result := TwoTapes.StagedDecoder.advance F (fun _ _ => false) s.work ()
      (texTwoTapeOriginalScan c)
    pack result (if act.moveInputRight then cursor+1 else cursor)
  change realize (D.transition (OriginalPaperPreDriverPhase.working ctrl)
    (latch.map (fun (l : LatchedInput (OriginalPaperParallelAction k Γ)) => l.symbol))
    none (texTwoTapeOriginalScan c) none)=_
  rw [actual]
  exact congrArg (fun result => pack result cursor)
    (texTwoTapeOriginalAdvanceRow T c (OriginalPaperPreDriverPhase.working ctrl) liftNext reply
      (fun _ _ => false) ordinal coin)

end TwoTapes.Physical.Preparation
