module
public import WindowTexActualRecursiveFrameOwnerTransportMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Transfer the genuine already available strictly smaller enriched recursive IH
to the exact current parent's physical rectangle. Child I1 supplies its own real
rectangle grants, which put every actual paid child head inside the parent's
local lease. The same child receipt is returned, without executing or electing
another child, and the same fixed program is retained. -/
theorem texActualStrictRecursiveIHWithExactParentOwnerMaterial
    {q u v a b k g pa pb:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (zero entry returned:Fin q) (high:Fin a→Bool)
    (token first last:Fin b→Bool) (U:UnaryCountCodec a b pa pb) (V:TexStationaryRecordView pb k g)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft:Fin b→Bool) (recordEnd:Fin b→Fin 2)
    (epochStart price parentRow parentS K SB:Nat) (A1 Bp:Int)
    (parent:Configuration q a b) (logical:TexActualVirtualRecordMaterial k g) (ordinal cursor:Nat)
    (ownsA ownsB writesA writesB:Int→Prop)
    (parentInput:TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart parentRow parentS K SB
      A1 Bp parent logical ordinal cursor ownsA ownsB writesA writesB)
    (smaller:∀ e row,e<parentS→∀ (Ac Bchild:Int) (c:Configuration q a b) (lg:TexActualVirtualRecordMaterial k g)
      (virtual:Fin v) (o co cur:Nat) (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row e K SB
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^e,recordEnd (c.tapeB (Bchild+Int.ofNat e+Int.ofNat i))=(if i=4*2^e then (1:Fin 2) else 0)) →
      (∀ i≤4*2^e,recordLeft (c.tapeB (Bchild+Int.ofNat e+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row e K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB) :
    let localA:=fun z:Int=>A1≤z∧z<A1+Int.ofNat (K*2^parentS)
    let localB:=fun z:Int=>Bp≤z∧z<Bp+Int.ofNat (SB*2^parentS)
    ∀ e row,e<parentS→∀ (Ac Bchild:Int) (c:Configuration q a b) (lg:TexActualVirtualRecordMaterial k g)
      (virtual:Fin v) (o co cur:Nat) (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row e K SB
        Ac Bchild c lg o cur localA localB writesA writesB →
      (∀ i≤4*2^e,recordEnd (c.tapeB (Bchild+Int.ofNat e+Int.ofNat i))=(if i=4*2^e then (1:Fin 2) else 0)) →
      (∀ i≤4*2^e,recordLeft (c.tapeB (Bchild+Int.ofNat e+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row e K SB Ac Bchild c lg virtual o co cur lat localA localB :=by
  intro localA localB e row strict Ac Bchild c lg virtual o co cur lat input childEnd childLeft
  have aMono (z:Int)(h:localA z):ownsA z :=
    (parentInput.2.2.2.2.2.2.2.1 z h.1 h.2).1
  have bMono (z:Int)(h:localB z):ownsB z :=
    (parentInput.2.2.2.2.2.2.2.2 z h.1 h.2).1
  have actualInput:=texActualRecursiveFrameInputWidenOwnerMaterial zero entry high token first last U V source epochStart row e K SB
    Ac Bchild c lg o cur localA localB writesA writesB ownsA ownsB writesA writesB aMono bMono (fun _ h=>h) (fun _ h=>h) input
  have selected:=smaller e row strict Ac Bchild c lg virtual o co cur lat actualInput childEnd childLeft
  exact texActualRecursiveEndpointReceiptReownFromRectangleMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
    epochStart price row e K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB localA localB
    (fun z lo hi=>(input.2.2.2.2.2.2.2.1 z lo hi).1)
    (fun z lo hi=>(input.2.2.2.2.2.2.2.2 z lo hi).1) selected

end TwoTapes.Physical.Preparation
