module
public import WindowTexActualRecursiveI4EndpointReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Compact actual unit I4 endpoint on the very same chosen
physical Work. It retains the original returned state and homes,
literal 13-paid actual Work, one virtual source round, real head
rectangles/ownership, proper firstness, permanent A and independent
stationary B/recordLeft custody, absent token, and actual tree.
No physical run is asserted by the definition. -/
def TexActualUnit13EndpointMaterial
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
    (out:TexActualVirtualRecordMaterial k g)(tree:ClockTree):Prop:=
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
  ClockTree.TexActualExponentCertificate source epochStart price 0 row tree

/-- Extract exactly one actual unit witness and normalize its
literal paid clock at the generic original I4 boundary. Every
field and the tree is the same native supplied receipt; no
new run, selected physical model, or independent witness. -/
theorem texActualUnit13EndpointFromReceiptMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool) (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop)
    (actual:TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row 0 K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB):
    ∃ finish virt ord co cur lat rows out tree,
      TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationaryB recordLeft
        epochStart price row K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB finish virt ord co cur lat rows out tree :=by
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,_paidPos,ret,headA,headB,work,exit,curAt,ordAt,visits,firstness,_header,Akeep,Bkeep,_positiveLeft,unitLeft,unit,beginAt,stopAt,cert⟩:=actual
  obtain ⟨noToken,exactPaid⟩:=unit rfl
  rw [exactPaid] at work visits firstness Akeep stopAt
  refine ⟨finish,virt,ord,co,cur,lat,rows,out,tree,ret,headA,headB,work,?_,curAt,ordAt,?_,firstness,Akeep,?_,?_,noToken,beginAt,stopAt,cert⟩
  · simpa only [Nat.pow_zero,show Int.ofNat 0=(0:Int) from rfl,Int.add_zero] using exit
  · simpa only [Nat.pow_zero,Nat.mul_one,texActualNonrootPhysicalWrap] using visits
  · intro i hi
    simpa only [texActualNonrootPhysicalWrap,show Int.ofNat 0=(0:Int) from rfl,Int.add_zero] using Bkeep i hi
  · intro i hi
    simpa only [show Int.ofNat 0=(0:Int) from rfl,Int.add_zero] using unitLeft rfl i hi

end TwoTapes.Physical.Preparation
