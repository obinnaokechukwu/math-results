module
public import WindowTexActualReachedZeroAllPaidPrefixesMaterial
public import WindowTexActualUnitWrittenTapeObserverProtectedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- All paid prefixes of the actual local unit13 preserve the
whole B stationary observer at each real raw B address, including
the return token if it is part of that observer. The only observer
premise is the actual unit setter law at one written raw word; no
global physical custody or completed Work is assumed. -/
theorem texActualReachedZeroPrefixBFieldCustodyMaterial
    {q u a b v k g : Nat}{OB : Type}
    (T : Table q a b) (zero returned : Fin q) (highA : Fin a→Bool)
    (E : TexUnitRecordState b ≃ Fin u) (symbol : Fin b→Fin k→Fin g)
    (putRecord : Fin b→(Fin k→Fin g)→(Fin k→Bool)→Fin b)
    (dummy : TexUnitExternalCommand k g)
    (old : OriginalPaperPreWorkProgram 2 k (TexUnitOriginalPortState u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (virtualNext : Fin v→OriginalPaperParallelAction k (Fin g)→(Fin 5→Fin b)→Fin v)
    (returnMode : Fin v→Fin u) (c : Configuration q a b) (gate : c.state=zero)
    (high : highA (c.tapeA c.headA)=true)
    (initial : Fin 5→Fin b) (ctrl : Fin v) (cmd : OriginalPaperParallelAction k (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (credit : cursor≤ordinal+1) (fresh : source cursor=some cmd)
    (observer : Fin b→OB)
    (keeps : ∀ w sy mk,observer (putRecord w sy mk)=observer w) :
    let launch:=texUnitReadMode E 0 initial
    let base:=texUnitOriginalPreProgramReturn E symbol putRecord old virtualNext returnMode
    let bank:=texUnitMountedPreProgram E symbol putRecord dummy base
    let P:=texUnitSplitOriginalProgram T zero returned launch highA bank
    let seed : Configuration u a b:=⟨launch,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let command:=fun (_ : Fin k→Fin g) j=>((cmd j).1,texUnitMotionFromOriginal (cmd j).2)
    let R:=run (texUnitFiveRecordTable E symbol putRecord command) seed
    let words:=fun i : Fin 5=>c.tapeB (c.headB+Int.ofNat i.val)
    let v':=virtualNext ctrl cmd words
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
    let _Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
    let start : State:=⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ordinal coin,cursor,latch⟩
    let _readAt:=fun n : Nat=>
      (⟨texTwoTapeOriginalConfig (R n) (.working (if n=5 then .inr (.inr (.reportDue (R n).state ctrl))
        else .inr (.inl ((R n).state,ctrl)))) ordinal coin,cursor,latch⟩ : State)
    let _reportAt : State:=⟨texTwoTapeOriginalConfig (R 5) (.inputReady (.inr (.inr (.commandDue (R 5).state ctrl))))
      (ordinal+1) 0,cursor,latch⟩
    let _writeAt:=fun n : Nat=>
      (⟨texTwoTapeOriginalConfig (R (5+n)) (.working (if 5+n=10 then .inl (returned,v')
        else .inr (.inr (.writing (R (5+n)).state ctrl cmd)))) (ordinal+1) 0,
        cursor+1,some ⟨cursor,cmd⟩⟩ : State)
    ∀ t≤13, ∀ z rs, texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ∀ j : Int, ∃ w : Fin b,z.work.tape (1,j)=some (.inr w) ∧ observer w=observer (c.tapeB j) := by
  intro launch base bank P seed command R words v' State Report start readAt reportAt writeAt t ht z rs reached j
  have replay:=texUnitFiveRecordReplay E symbol putRecord command seed initial (show seed.state=texUnitReadMode E 0 initial from rfl)
  obtain ⟨actualState,actualRows,work,which⟩:=
    texActualReachedZeroAllPaidPrefixesMaterial T zero returned highA E symbol putRecord dummy old virtualNext returnMode
      c gate high initial ctrl cmd source coins ordinal coin cursor latch credit fresh t ht
  have same : z=actualState := congrArg Prod.fst (Option.some.inj (reached.symm.trans work))
  rw [same]
  have readTape : ∀ n≤5,(R n).tapeB=c.tapeB := by
    intro n hn
    have eq:=congrArg (fun x : Configuration u a b=>x.tapeB) (replay.1 n hn)
    exact eq
  let edit:=texUnitSingleRoundRecord symbol putRecord command
  have editKeeps : ∀ i w,observer (edit (words 2) w i)=observer w := by
    intro i w
    unfold edit texUnitSingleRoundRecord
    exact keeps _ _ _
  have writeKeep : ∀ n≤5,observer ((R (5+n)).tapeB j)=observer (c.tapeB j) := by
    intro n hn
    have eq:=congrArg (fun x : Configuration u a b=>x.tapeB) (replay.2.1 n hn)
    have tape : (R (5+n)).tapeB=texUnitWrittenTape edit (words 2) c.headB c.tapeB n := eq
    rw [tape]
    exact texActualUnitWrittenTapeObserverProtectedMaterial edit (words 2) c.headB c.tapeB observer editKeeps n j
  rcases which with atStart | reading | reporting | writing
  · obtain ⟨_,state,_⟩:=atStart
    rw [state]
    exact ⟨c.tapeB j,rfl,rfl⟩
  · obtain ⟨n,hn,_,state,_⟩:=reading
    rw [state]
    refine ⟨(R n).tapeB j,rfl,?_⟩
    rw [readTape n hn]
  · obtain ⟨_,state,_⟩:=reporting
    rw [state]
    refine ⟨(R 5).tapeB j,rfl,?_⟩
    rw [readTape 5 (by decide)]
  · obtain ⟨n,hn,_,state,_⟩:=writing
    rw [state]
    exact ⟨(R (5+n)).tapeB j,rfl,writeKeep n hn⟩

end TwoTapes.Physical.Preparation
