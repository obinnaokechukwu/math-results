module
public import WindowTexActualMovingMountedReturnPacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual deterministic moving return output without the independent
already attained caller inlet. -/
structure TexActualMovingReturnedOutputMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))
    (mode:Fin q)(Aj W Bc:Int)(m e K paid:Nat)
    (center:Fin k → Int)(reverse:Fin k → Bool)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (resumed out:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):Prop where
  modeRead:out.state=mode
  poseA:out.headA=Aj
  poseB:out.headB=W+Int.ofNat (6*m)
  paidCap:paid≤(2*K+(k+10)+45)*m+4+k*(26*m+2*k+8)+(2*(k+10)+3)*m
  returnedWindow:∀ l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (center l) m (reverse l) i
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (W+Int.ofNat i))) l=
      (logicalOut.data l z,decide (z=logicalOut.head l))
  zeroCues:∀ l:Fin k,∀ z,W≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m) → texEpochLaneGuideRead D hg (out.tapeB z) l.castSucc=false
  off:∀ z,z<Bc ∧ (z<W∨W+Int.ofNat (6*m)<z) → out.tapeB z=resumed.tapeB z
  rawHeld:∀ z,z<Bc → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (resumed.tapeB z))
  headerHeld:∀ z,Bc≤z → texActualMovingHeaderLetterMaterial hd hr hg (out.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (resumed.tapeB z)
  leftHeld:∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (resumed.tapeB z)
  permanentHeld:∀ z,consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z))=
    consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (resumed.tapeA z))
  exteriorA:∀ z,(∀ i<K*m,z≠Aj+Int.ofNat i) → out.tapeA z=resumed.tapeA z
  nav:∀ i<K*m,let w:=out.tapeA (Aj+Int.ofNat i)
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp w
    rulerLowBit (unitRulerBits nav)=decide (i=0)∧rulerHighBit (unitRulerBits nav)=decide (i+1=K*m)∧
      texSelectedAllocatorRawOrigin ha0 nav=false∧rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)
  wall:∀ i≤6*m,texEpochLaneGuideRead D hg (out.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)


theorem texActualMovingReturnedStageOfOutputsMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h)(E:Fin p≃(Fin k→Fin g×Bool))(blank:Fin g)
    (resumeMode mode:Fin q)(ordinary:Bool)(Aj W Bc B0 ALo:Int)(m u e j K paid:Nat)
    (center:Fin k→Int)(reverse:Fin k→Bool)(used head:Fin k→Nat)
    (logical logicalOut:TexActualVirtualRecordMaterial k g)
    (x resumed out:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (inlet:TexActualMovingEarnedPhysicalInletMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank
      resumeMode ordinary Aj W Bc B0 ALo m u e j center reverse used head logical logicalOut x resumed)
    (output:TexActualMovingReturnedOutputMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E mode Aj W Bc m e K paid center reverse logicalOut resumed out):
    TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank mode ordinary Aj W Bc B0 ALo m u e j K paid center reverse used logicalOut x resumed out :=
  ⟨output.modeRead,output.poseA,output.poseB,output.paidCap,inlet.resumeShort,inlet.resumeRight,inlet.resumeArith,inlet.resumeIndex,
    inlet.resumeHeader,inlet.resumeSigns,inlet.resumeLeft,inlet.resumeReserve,inlet.resumeSaved,
    output.returnedWindow,output.zeroCues,output.off,output.rawHeld,output.headerHeld,output.leftHeld,output.permanentHeld,output.exteriorA,output.nav,output.wall⟩

end TwoTapes.Physical.Preparation
