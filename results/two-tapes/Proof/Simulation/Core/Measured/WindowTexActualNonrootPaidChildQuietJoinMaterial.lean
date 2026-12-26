module
public import WindowTexActualWrappedFrameReturnMaterial
public import WindowTexConcreteActualRunBLeftRawMaterial
public import WindowTexOriginalNonrootTwoQuietCallerRowsMaterial
public import WindowTexUnitOriginalPortTwoPaidTicks
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual child Work followed by its real two caller ticks on the
same original unit-split physical program. The only row premises
are the literal returned/peek rows of its table. No caller trace,
return-code equality at the end, or future report is postulated.
The saved full word is protected by the child's paid prefix lease;
the genuine quiet-row theorem reads its code and WorkJoin appends
the actual caller reports. This is the physical part of the strict
recursive return, independent of the yet unpaid virtual/tree data. -/
theorem texActualNonrootResumeOfPaidWrappedChild
    {q u v a b k g : Nat}
    (S : Table q a b) (zero returned peek : Fin q)
    (retAway : returned≠zero) (peekAway : peek≠zero)
    (code : Fin b→Fin 4) (resumeFor : Fin 4→Fin q)
    (saved : Fin 4) (nonroot : saved≠0)
    (retRow : ∀ x y,S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow : ∀ x y,code y≠0→S peek x y=⟨resumeFor (code y),x,y,.stay,.right⟩)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (child finish : Configuration q a b) (Bc : Int) (paid : Nat)
    (ctrl virt : Fin v) (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (atReturn : finish.state=returned) (headB : finish.headB=Bc)
    (authored : code (child.tapeB (Bc-1))=saved)
    (ownsA ownsB : Int→Prop) (ownCode : ownsB (Bc-1))
    (actual :
      texUnitOriginalRunWork (originalPaperPreDriver
        (texUnitSplitOriginalProgram S zero returned launch high unit)) source coins paid
        (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=
        some (texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat,rows))
    (visits : ∀ t≤paid,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver
        (texUnitSplitOriginalProgram S zero returned launch high unit)) source coins t
        (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=some (z,rs)→
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1) ∧ Bc≤z.work.header.heads 1) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S finish
    let W (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x virt ord co cur lat
    finish.tapeB (Bc-1)=child.tapeB (Bc-1) ∧
    R 1=⟨peek,finish.tapeA,finish.tapeB,finish.headA,finish.headB-1⟩ ∧
    R 2=⟨resumeFor saved,finish.tapeA,finish.tapeB,finish.headA,finish.headB⟩ ∧
    code ((R 1).tapeB (R 1).headB)=saved ∧
    (∀ t≤2,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+2)
      (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=
      some (W (R 2),rows++texTwoTapeOriginalQuietReports R cur ord 0 2) := by
  intro P R W
  have runChild : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid
      (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=some (W finish,rows) := actual
  have raw:=texConcreteActualRunBLeftRaw (originalPaperPreDriver P) source coins Bc paid
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch) (W finish) rows runChild
    (fun t ht z rs hrun=>(visits t ht.le z rs hrun).2.2)
  have savedWhole : finish.tapeB (Bc-1)=child.tapeB (Bc-1) := by
    have held:=raw (Bc-1) (by omega)
    have proj:=congrArg (fun w:Option (TexTwoTapeOriginalWord a b)=>
      match w with | some (.inr y)=>some y | _=>none) held
    change some (finish.tapeB (Bc-1))=some (child.tapeB (Bc-1)) at proj
    exact Option.some.inj proj
  have caller : code (finish.tapeB (finish.headB-1))=saved := by
    rw [headB,savedWhole]
    exact authored
  have vfinal := visits paid (Nat.le_refl _) (W finish) rows runChild
  have ownA : ownsA finish.headA := vfinal.1
  have ownB : ownsB finish.headB := vfinal.2.1
  have ownCaller : ownsB (finish.headB-1) := by rw [headB]; exact ownCode
  have quiet:=texOriginalNonrootTwoQuietCallerRows S zero returned peek retAway peekAway
    code resumeFor saved nonroot retRow peekRow launch high unit virt finish
    atReturn caller ownsA ownsB ownA ownB ownCaller source coins ord co cur lat
  obtain ⟨first,second,readback,lease,runQuiet⟩:=quiet
  have paidQuiet : texUnitOriginalRunWork (originalPaperPreDriver P) source coins 2 (W finish)=
      some (W (R 2),texTwoTapeOriginalQuietReports R cur ord 0 2):=runQuiet 2 (Nat.le_refl _)
  refine ⟨savedWhole,first,second,readback,lease,?_⟩
  exact texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins paid 2
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch) (W finish) (W (R 2))
    rows (texTwoTapeOriginalQuietReports R cur ord 0 2) runChild paidQuiet

end TwoTapes.Physical.Preparation
