module
public import WindowTexActualInitialLaneMiddleReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True actual named middle four bank cut producer, directly from the native attained broadcast measured continuation. -/
theorem texActualInitialLaneMiddleProducerMaterial {p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (negative : Bool)
    (x : Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
    (A1 Bp : Int) (K s u m L N : Nat)
    (kp : 0<k) (mp : 0<m) (up : 0<u) (uScale : u≤2*m) (two : 2*m≤L) (header : s+1≤L) (Kroom : 8≤K)
    (before order mirror reflected : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB reflectedB : Int→Fin (TexEpochRecordGuideSize r*b))
    (atA : x.headA=A1+Int.ofNat (K*m))
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (before (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (orderProtected : ∀ z,texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (order z)=
      texEpochIncomingSlotProtected hp (before z))
    (mirrorEcho : mirror=order)
    (reflectRaw : ∀ z,stationarySlotOld (by decide : 0<2) (reflected z)=
      stationarySlotOld (by decide : 0<2) (mirror z))
    (origin : ∀ i≤K*m,texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (reflected (A1+Int.ofNat i))=decide (i=0))
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (reflected z))
    (broadcastExterior : ∀ z,(∀ j<N,∀ i<m,z≠x.headA+Int.ofNat (j*(K*m)+i))→x.tapeA z=reflected z)
    (reflectGuide : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflectedB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (beforeB z))
    (broadcastEcho : x.tapeB=reflectedB)
    (recordEnd : Fin b→Bool)
    (wholeFirst : ∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (reflected (A1+Int.ofNat i))))=decide (i+1=K*m))
    (stationReflect : ∀ i≤4*L,reflectedB (Bp+Int.ofNat s+Int.ofNat i)=beforeB (Bp+Int.ofNat s+Int.ofNat i))
    (stationLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (beforeB (Bp+Int.ofNat s+Int.ofNat i))=decide (i=0))
    (stationEnd : ∀ i≤4*L,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg)
      (beforeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i=4*L))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i≤K*m,ownsA (A1+Int.ofNat i)) (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)) :
    let n:=k+10
    let S:=n+15
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((n+2)*m)
    let high:=Bc-2
    x.headB=high →
    (∀ z,W≤z→z<high→texEpochRecordLeftRead hg (beforeB z)=decide (z=W)) →
    (∀ i≤6*m,texEpochLaneGuideRead G hg (beforeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ z,Bp≤z→z<Bp+Int.ofNat (S*L) → ownsB z∧writesB z) →
    let lastLane:=decide (lane.val+1=k)
    let cleanTable:=texActualSelectedFirstCleanupRewindTableMaterial (b:=b) h0 hN hw ha hA hp G hg lastLane
    let cleanPaid:=1+(K*m+1)
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let signTable:=texActualFirstSignUniformTableMaterial (b:=b) G hg negative lo hi lane
    let signPaid:=(n+12)*m+lane.val+2
    let sign:=W+Int.ofNat (8*m+1+lane.val)
    let Dp:=Bp+Int.ofNat s
    let highTable:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=TexActualSuccessShiftA p a) G hg recordEnd
    let highPaid:=(8*m+1+lane.val)+4*L+3
    let navHigh:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*b) navHigh
    let advancePaid:=K*m+1
    let F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b):=
      ⟨x,cleanTable,cleanPaid,signTable,signPaid,highTable,highPaid,advance,advancePaid⟩
    TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F beforeB A1 Dp high sign K m L ownsA ownsB := by
  intro n S W Bc high atHigh wLeft wHigh rect lastLane cleanTable cleanPaid lo hi signTable signPaid sign Dp
    highTable highPaid navHigh advance advancePaid F
  obtain ⟨cleanCut,cleanClock,signCut,signClock,aPose,bPose,sameA,ext,cleanRaw,cleanClear,cleanEcho,
    signRead,signExterior,signOther,signLeft,signRaw,hCut,hClock,aCut,aClock,finalA,finalB,finalAEcho,
    finalBEcho,highChart,held,outside,stationRaw,stationLeftNow⟩:=
    texActualSelectedAnyLaneAfterBroadcastThroughHighMaterial h0 hN hw ha hA hp G hg lane negative x A1 Bp
      K s u m L N kp mp up uScale two header Kroom before order mirror reflected beforeB reflectedB atA short orderProtected
      mirrorEcho reflectRaw origin navHeld broadcastExterior reflectGuide broadcastEcho recordEnd wholeFirst stationReflect
      stationLeft stationEnd ownsA ownsB writesB leaseA parentA atHigh wLeft wHigh rect
  exact ⟨cleanCut,cleanClock,signCut,signClock,aPose,bPose,sameA,ext,cleanRaw,cleanClear,cleanEcho,
    signRead,signExterior,signOther,signLeft,signRaw,hCut,hClock,aCut,aClock,finalA,finalB,finalAEcho,
    finalBEcho,highChart,held,outside,stationRaw,stationLeftNow⟩

end TwoTapes.Physical.Preparation
