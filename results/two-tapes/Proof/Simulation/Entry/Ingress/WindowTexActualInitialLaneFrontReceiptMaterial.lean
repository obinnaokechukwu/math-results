module
public import WindowTexActualSelectedAnyLaneThroughBroadcastMaterial
public import WindowTexActualInitialLaneBroadcastAChartCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Finite static bank data and actual clock arguments only.
Intermediate configurations are defined by the literal runs,
never supplied as independent physical tapes. This is an
elaboration boundary for the resource-bounded native proof. -/
structure TexActualInitialLaneFrontTraceMaterial (a b : Nat) where
  order : Table 13 a b
  seed : Configuration 13 a b
  orderPaid : Nat
  reach : Table 4 a b
  reachPaid : Nat
  reflect : Table 36 a b
  reflectPaid : Nat
  broadcast : Table 10 a b
  broadcastPaid : Nat

namespace TexActualInitialLaneFrontTraceMaterial

def ordered {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 13 a b :=
  run F.order F.seed F.orderPaid

def reachSeed {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 4 a b :=
  phaseSpliceView 0 F.ordered

def mirrored {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 4 a b :=
  run F.reach F.reachSeed F.reachPaid

def reflectSeed {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 36 a b :=
  phaseSpliceView 0 F.mirrored

def reflected {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 36 a b :=
  run F.reflect F.reflectSeed F.reflectPaid

def broadcastSeed {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 10 a b :=
  phaseSpliceView 0 F.reflected

def broadcasted {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) : Configuration 10 a b :=
  run F.broadcast F.broadcastSeed F.broadcastPaid

end TexActualInitialLaneFrontTraceMaterial

theorem texActualInitialLaneFrontTracePhaseViewMaterial {a b : Nat} (F : TexActualInitialLaneFrontTraceMaterial a b) :
    F.reachSeed=phaseSpliceView 0 (run F.order F.seed F.orderPaid) ∧
    F.reflectSeed=phaseSpliceView 0 (run F.reach F.reachSeed F.reachPaid) ∧
    F.broadcastSeed=phaseSpliceView 0 (run F.reflect F.reflectSeed F.reflectPaid) := ⟨rfl,rfl,rfl⟩

/-- Actual front cuts and exact physical chart evidence. A proof of
this proposition must be built from the actual fixed front runs.
The fields are deliberately named so the later native proof need
not elaborate the entire giant earlier proposition a second time. -/
structure TexActualInitialLaneFrontReceiptMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (F : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (A1 Dp Bc B0 : Int) (K N m L q0 used : Nat)
    (ownsA ownsB : Int→Prop) : Prop where
  early : ∀ t<F.orderPaid,(run F.order F.seed t).state≠8 ∧ (run F.order F.seed t).state≠10 ∧ (run F.order F.seed t).state≠12
  hit : F.ordered.state=(if 2*L=q0 then (8:Fin 13) else if 2*L<q0 then 10 else 12)
  orderClock : F.orderPaid≤8*L
  orderVisits : ∀ t≤F.orderPaid,ownsA (run F.order F.seed t).headA∧ownsB (run F.order F.seed t).headB
  reachCut : TexEpochMeasuredBankCut F.reach F.reachSeed F.reachPaid 3 ownsA ownsB
  reachClock : F.reachPaid≤(k+10+7)*L
  reflectCut : TexEpochMeasuredBankCut F.reflect F.reflectSeed F.reflectPaid 35 ownsA ownsB
  reflectClock : F.reflectPaid≤(K+12)*L
  broadcastCut : TexEpochMeasuredBankCut F.broadcast F.broadcastSeed F.broadcastPaid 9 ownsA ownsB
  broadcastClock : F.broadcastPaid≤(2*K+4)*L
  bA : F.broadcasted.headA=A1+Int.ofNat (K*m)
  bB : F.broadcasted.headB=Bc-2
  bEcho : F.broadcasted.tapeB=F.reflected.tapeB
  bInk : ∀ j<N,∀ i<m,let w:=F.broadcasted.tapeA (F.broadcasted.headA+Int.ofNat (j*(K*m)+i))
    texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
      ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
        (F.reflected.tapeA (F.broadcasted.headA+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
    texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
    stationarySlotPayload (by decide : 0<2) w=0
  bFlags : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
    (F.broadcasted.tapeA (F.broadcasted.headA+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)
  bNav : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (F.broadcasted.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (F.reflected.tapeA z)
  bExterior : ∀ z,(∀ j<N,∀ i<m,z≠F.broadcasted.headA+Int.ofNat (j*(K*m)+i))→ F.broadcasted.tapeA z=F.reflected.tapeA z
  bOther : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (F.broadcasted.tapeA z) j=texEpochIncomingSlotDatum hp E (F.reflected.tapeA z) j
  oProtected : ∀ z,texEpochIncomingSlotProtected hp (F.ordered.tapeA z)=texEpochIncomingSlotProtected hp (F.seed.tapeA z)
  oOther : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (F.ordered.tapeA z) j=texEpochIncomingSlotDatum hp E (F.seed.tapeA z) j
  rCap : ∀ i≤6*m,texEpochSlotOneWindowCap (F.reflected.tapeA (A1+Int.ofNat i))=decide (i=6*m)
  rRaw : ∀ z,stationarySlotOld (by decide : 0<2) (F.reflected.tapeA z)=stationarySlotOld (by decide : 0<2) (F.ordered.tapeA z)
  rExterior : ∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i)→ F.reflected.tapeA z=F.ordered.tapeA z
  rGuide : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (F.reflected.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (F.seed.tapeB z)
  rOther : ∀ j≠lane,∀ z,@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F.reflected.tapeB z)) j=
    @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F.seed.tapeB z)) j
  rBExterior : ∀ z,(∀ i<m,z≠B0+Int.ofNat i)→ F.reflected.tapeB z=F.seed.tapeB z
  rBShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (F.broadcasted.tapeB (B0+Int.ofNat (m-1-i)))
    rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m)
  rOrigin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (F.reflected.tapeA (A1+Int.ofNat i))=decide (i=0)
  rFirst : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (F.reflected.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m)
  rWhole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
    (F.reflected.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)
  bShortNow : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (F.broadcasted.tapeA (A1+Int.ofNat i))
    rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m)
  bCapNow : ∀ i≤6*m,texEpochSlotOneWindowCap (F.broadcasted.tapeA (A1+Int.ofNat i))=decide (i=6*m)
  bOrigin : ∀ i≤(N+1)*(K*m),texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (F.broadcasted.tapeA (A1+Int.ofNat i))=decide (i=0)
  bFirst : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
    (F.broadcasted.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m)
  bWhole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
    (F.broadcasted.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m)

end TwoTapes.Physical.Preparation
