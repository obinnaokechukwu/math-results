module
public import WindowTexActualMovingEarnedCallerPacketMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreAnyMovingAttainedChildSavedCallerBpPrefixFenceReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual selected moving pre/child cut and ONE earned smaller
recursive receipt. Raw caller production has not yet been unpacked
and no physical future trace is represented. -/
structure TexActualMovingAttainedPreChildPacketMaterial {q A B k g pa pb:Nat}{OA OB C:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q (10*B^5+1) 1 k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (zero entry returned:Fin q)(high:Fin A→Bool)(token first last:Fin B→Bool)
    (U:UnaryCountCodec A B pa pb)(V:TexStationaryRecordView pb k g)
    (read:Fin B→Fin k→Fin g)(marked:Fin B→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord A B)→OA)(stationaryB:Option (TexTwoTapeOriginalWord A B)→OB)
    (recordLeft:Fin B→Bool)(observer:Fin A→C)
    (epochStart price row s j e K SB:Nat)(Aj W Bc:Int)
    (x:Configuration q A B)(logical:TexActualVirtualRecordMaterial k g)(ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop) where
  prePaid:Nat
  child:Configuration q A B
  childEq:child=run S x prePaid
  strict:e<s
  input:TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (row*arity s+j) e K SB
    Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB
  picked:TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
    epochStart price (row*arity s+j) e K SB Aj Bc child logical (0:Fin 1) ordinal coin cursor latch ownsA ownsB
  work:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) z (0:Fin 1) ordinal coin cursor latch
    ∀ t≤prePaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap x)=some
      (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)
  visits:∀ t≤prePaid,ownsA (run S x t).headA∧ownsB (run S x t).headB
  lower:∀ t≤prePaid,W≤(run S x t).headB
  protectedRows:∀ t≤prePaid,∀ z,observer ((run S x t).tapeA z)=observer (x.tapeA z)
  exterior:∀ t≤prePaid,∀ z,z<W→(run S x t).tapeB z=x.tapeB z

/-- The true current child input raw fields on that same attained cut. -/
structure TexActualMovingAttainedPreChildPhysicalMaterial {q a b p h k g:Nat}
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h)(E:Fin p≃(Fin k→Fin g×Bool))(blank:Fin g)
    (Aj W Bc:Int)(m:Nat)(ordinary:Bool)(used head:Fin k→Nat)(center:Fin k→Int)(reverse:Fin k→Bool)
    (logical:TexActualVirtualRecordMaterial k g)
    (x child:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):Prop where
  caller:texActualLaneGuideCallerCode (texEpochRecordGuidePos hg) (child.tapeB (Bc-1))=(2:Fin 4)
  words:∀ l i,i≤6*m→texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (W+Int.ofNat i))) l=
    (logical.data l (texActualOrientedWindowColumnMaterial (center l) m (reverse l) i),decide (texActualOrientedWindowColumnMaterial (center l) m (reverse l) i=logical.head l))
  cues:∀ l z,W≤z→z<Bc→texEpochLaneGuideRead D hg (child.tapeB z) l.castSucc=decide (z=W+Int.ofNat (if reverse l then head l+2*m else head l-2*m))
  signs:∀ l,texEpochLaneGuideRead D hg (child.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l
  wall:∀ i≤6*m,texEpochLaneGuideRead D hg (child.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)
  beforeW:∀ z,z<W→child.tapeB z=x.tapeB z
  rawHeld:∀ z,z<Bc-1→texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))
  callerBp:texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (child.tapeB (Bc-1))=1
  saved:ordinary=true→
    (∀ i≤m+1,texEpochRecordLeftRead hg (child.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1)) ∧
    ∀ l i,i<m→texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (child.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) l=
      (if i<used l then (texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) l).1 else blank,decide (i<used l))
  left:∀ i≤6*m,texEpochRecordLeftRead hg (child.tapeB (W+Int.ofNat i))=decide (i=0)
  reserved:∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (child.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))
  aExterior:∀ z,z<Aj∨Aj+Int.ofNat (4*m)<z → child.tapeA z=x.tapeA z

end TwoTapes.Physical.Preparation
