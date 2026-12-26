module
public import WindowTexActualUnit13EndpointMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact public field projection for the opaque compact
actual unit13 endpoint. The conclusion is literally the
definition body, letting downstream consumers avoid unfolding
a dependent proof in an extended selected-machine context. -/
theorem texActualUnit13EndpointFieldsMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token:Fin b→Bool) (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop)
    (finish:Configuration q a b)(virt:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (out:TexActualVirtualRecordMaterial k g)(tree:ClockTree)(actual : TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationaryB recordLeft
      epochStart price row K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB finish virt ord co cur lat rows out tree) :
  let start:=texActualNonrootPhysicalWrap (u:=u) c ctrl ordinal coin cursor latch
  let stop:=texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat
  finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bp ∧
  texUnitOriginalRunWork (originalPaperPreDriver P) source coins 13 start=some (stop,rows) ∧
  TexActualVirtualExitMaterial source 1 cursor Bp read marked c finish logical out rows ∧
  cur=cursor+1 ∧ ord=ordinal+1 ∧
  (∀ t≤13,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
    (ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
    A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat K∧
    Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat S) ∧
  (∀ t<13,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
    ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
  (∀ t≤13,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
    ∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j))) ∧
  (∀ i≤4,stationaryB (stop.work.tape (1,Bp+Int.ofNat i))=stationaryB (start.work.tape (1,Bp+Int.ofNat i))) ∧
  (∀ i≤4,recordLeft (finish.tapeB (Bp+Int.ofNat i))=recordLeft (c.tapeB (Bp+Int.ofNat i))) ∧
  token (finish.tapeB Bp)=false ∧
  texActualTreeBegin tree=0 ∧ texActualTreeStop tree=13 ∧
  ClockTree.TexActualExponentCertificate source epochStart price 0 row tree :=actual

end TwoTapes.Physical.Preparation
