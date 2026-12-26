module
public import WindowTexActualMovingShiftedPhysicalPacketCompactMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual success49 and actual next decision20. The two clocks,
wrappers and exact physical field custody belong to the same paid
run; no next source child is represented. -/
structure TexActualMovingSuccessContinuationPacketGenericMaterial {q A B k g V:Nat}
    (word:Fin B→Fin k→Fin g×Bool)(datumRead:Fin A→Fin k→Fin g×Bool)
    (navRead:Fin A→Fin V)(shortARead:Fin A→Fin 4)
    (leftRead:Fin B→Bool)(guideRead:Fin B→Fin (k+1)→Bool)(rawGuide:Fin B→Bool)
    (counterLo counterHi counterDigit:Fin B→Bool)(shortBRead:Fin B→Fin 4)
    (capRead:Fin A→Bool)(flagRead:Fin A→Fin 2)
    (nextMode:Fin q)(Aj AjNext W Bc B0 ALo:Int)(m u j K:Nat)
    (x:Configuration q A B) where
  successPaid:Nat
  decisionPaid:Nat
  ready:Configuration q A B
  out:Configuration q A B
  successDate:successPaid=1+(m+4)+(((Bc-1)-(W+Int.ofNat (7*m+1))).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m))+
    ((u+(m+(m+m))+u)+u+(4*m+2+4*m+1)+(((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1))
  decisionDate:decisionPaid=1+(((Bc-1)-(W+Int.ofNat (6*m))).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u)+(((Bc-2)-(W+Int.ofNat (6*m))).toNat+1+1)
  echoA:out.tapeA=ready.tapeA
  echoB:out.tapeB=ready.tapeB
  state:out.state=nextMode
  poseA:out.headA=AjNext
  poseB:out.headB=W+Int.ofNat (6*m)
  successCap:successPaid≤(2*(k+10)+K+28)*m
  decisionCap:decisionPaid≤(2*(k+10)+3)*m
  capRetired:flagRead (out.tapeA Aj)=0
  datum:∀z l,datumRead (out.tapeA z) l=datumRead (x.tapeA z) l
  aOff:∀z,z≠Aj → (∀i≤4*m,z≠AjNext+Int.ofNat i) → out.tapeA z=x.tapeA z
  short:∀i<m,let w:=shortARead (out.tapeA (AjNext+Int.ofNat i))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  cap:∀i≤4*m,capRead (out.tapeA (AjNext+Int.ofNat i))=decide (i=4*m)
  nav:∀z,navRead (out.tapeA z)=navRead (x.tapeA z)
  count:texSlotCounterValue u (fun i=>counterDigit (out.tapeB (ALo+Int.ofNat i)))=j+1
  arith:∀i<u,let w:=out.tapeB (ALo+Int.ofNat i);counterLo w=decide (i=0)∧counterHi w=decide (i+1=u)
  shortB:∀i<m,let w:=shortBRead (out.tapeB (B0+Int.ofNat i))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  guide:∀z,rawGuide (out.tapeB z)=
    rawGuide (x.tapeB z)
  left:∀z,W≤z → z≤Bc-2 → leftRead (out.tapeB z)=decide (z=W)
  wall:∀z,W≤z → z≤W+Int.ofNat (8*m) → guideRead (out.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))
  zero:∀l:Fin k,∀z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → guideRead (out.tapeB z) l.castSucc=false
  signs:∀l:Fin k,guideRead (out.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=
    guideRead (x.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)
  bOff:∀z,z<W∨Bc≤z → out.tapeB z=x.tapeB z
  windowRaw:∀l i,i≤6*m → word (out.tapeB (W+Int.ofNat i)) l=
    word (x.tapeB (W+Int.ofNat i)) l

abbrev TexActualMovingSuccessContinuationPacketCompactMaterial {q a b p h k g:Nat}
    (_ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))
    (nextMode:Fin q)(Aj AjNext W Bc B0 ALo:Int)(m u j K:Nat)
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) : Type :=
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  TexActualMovingSuccessContinuationPacketGenericMaterial
    (fun v=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr v))
    (texEpochIncomingSlotDatum hp E)
    (texActualMovingStageNavReadMaterial hN hw ha hA hp)
    (texActualDetectorFixedShortRead hp ha hA)
    (texEpochRecordLeftRead hg) (texEpochLaneGuideRead D hg)
    (fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)))
    F.lo F.hi F.digit
    (fun w=>unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    texEpochSlotOneWindowCap (stationarySlotPayload (by decide:0<2))
    nextMode Aj AjNext W Bc B0 ALo m u j K x

/-- The genuine two consecutive measured quiet banks; raw physical
chart is a separate compact packet with the same deterministic
physical endpoints. -/
structure TexActualMovingSuccessContinuationQuietCutMaterial {q A B k g u v:Nat}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) (ctrl:Fin v)
    (ownsA ownsB:Int→Prop) (successPaid decisionPaid:Nat)(x ready out:Configuration q A B):Prop where
  readyEq:ready=run S x successPaid
  outEq:out=run S ready decisionPaid
  successWork:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z ctrl ordinal coin cursor latch
    ∀t≤successPaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap x)=
      some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)
  decisionWork:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z ctrl ordinal coin cursor latch
    ∀t≤decisionPaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap ready)=
      some (wrap (run S ready t),texTwoTapeOriginalQuietReports (run S ready) cursor ordinal 0 t)
  successVisits:∀t≤successPaid,ownsA (run S x t).headA∧ownsB (run S x t).headB
  decisionVisits:∀t≤decisionPaid,ownsA (run S ready t).headA∧ownsB (run S ready t).headB

end TwoTapes.Physical.Preparation
