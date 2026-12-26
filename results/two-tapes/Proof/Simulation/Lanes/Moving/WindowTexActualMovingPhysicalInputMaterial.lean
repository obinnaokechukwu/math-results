module
public import WindowTexActualFirstDecisionMovingInletFullFutureInvariantMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact live moving inlet on the selected physical carrier. The
same fields are consumed by the measured saver/incoming/code2 child
entry. All independent raw controls remain separate from the
logical signed W chart. -/
structure TexActualMovingPhysicalInputMaterial {q a b p h k g:Nat}
    (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h) (E:Fin p≃(Fin k→Fin g×Bool))
    (mode:Fin q) (ordinary:Bool) (Aj W Bc B0 ALo:Int) (m u e j:Nat)
    (logical:TexActualVirtualRecordMaterial k g) (head used:Fin k→Nat) (center:Fin k→Int) (sign:Fin k→Bool)
    (x:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):Prop where
  modeRead:x.state=mode
  poseA:x.headA=Aj
  poseB:x.headB=W+Int.ofNat (6*m)
  usedBound:∀ l,used l≤m
  headBound:∀ l,2*m≤head l∧head l≤4*m
  headValue:∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=logical.head l
  valid:ordinary=true→∀ l:Fin k,∀ i<m,(texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) l).2=decide (i<used l)
  window:∀ l i,i≤6*m→texActualDetectorRawBLaneWord hp hd hh hr E
    (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) l=
    (logical.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
      decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=logical.head l))
  signs:∀ l,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l
  shortA:∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (Aj+Int.ofNat i))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  navLow:∀ i≤4*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (Aj+Int.ofNat i))))=decide (i=0)
  capA:∀ i≤4*m,texEpochSlotOneWindowCap (x.tapeA (Aj+Int.ofNat i))=decide (i=4*m)
  left:∀ i≤6*m,texEpochRecordLeftRead hg (x.tapeB (W+Int.ofNat i))=decide (i=0)
  wall:∀ i≤6*m,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)
  reserved:∀ z,W+Int.ofNat (6*m)≤z→z≤W+Int.ofNat (8*m)→
    texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))
  outside:∀ l:Fin k,∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2→texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false
  right:∀ z,W≤z→z≤Bc-1→decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (x.tapeB z)=(1:Fin 2))=decide (z=Bc-1)
  header:let Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    (∀ i<e,let w:=x.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e)) ∧
    (e=0→Hdr.token (x.tapeB Bc)=false)
  savedClean:ordinary=true→∀ i≤m+1,texEpochRecordLeftRead hg (x.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=false
  shortB:∀ i<m,let w:=unitRulerBits (texFixedSecondBRead hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (B0+Int.ofNat i))))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  arith:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    ∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)
  counter:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=j

end TwoTapes.Physical.Preparation
