module
public import WindowTexActualSelectedAnyLaneCleanupSignAtReachedMaterial
public import WindowTexActualSelectedAnyLaneHighAdvanceAtReachedMaterial
public import WindowTexActualInitialLaneStationaryToHighInputMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual attained broadcast through measured cleanup, sign, stationary-high, and advance. All inputs of the high phase are proved from the same literal preceding cut. No future endpoint is supplied. -/
theorem texActualSelectedAnyLaneAfterBroadcastThroughHighMaterial {q p a b k r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (negative : Bool)
    (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*b))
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
    let cleanSeed:=phaseSpliceView (0:Fin 4) x
    let cleanPaid:=1+(K*m+1)
    let cleaned:=run cleanTable cleanSeed cleanPaid
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let signTable:=texActualFirstSignUniformTableMaterial G hg negative lo hi lane
    let signSeed:=phaseSpliceView (⟨0,by omega⟩ : Fin (19+k)) cleaned
    let signPaid:=(n+12)*m+lane.val+2
    let stop : Fin (19+k):=⟨19+k-1,by omega⟩
    let out:=run signTable signSeed signPaid
    let sign:=W+Int.ofNat (8*m+1+lane.val)
    let Dp:=Bp+Int.ofNat s
    let highTable:=texActualMirrorToStationaryHighAuthorTableMaterial (a:=TexActualSuccessShiftA p a) G hg recordEnd
    let highSeed:=phaseSpliceView (0:Fin 8) out
    let highPaid:=(8*m+1+lane.val)+4*L+3
    let highOut:=run highTable highSeed highPaid
    let navHigh:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let advance:=texActualAdvanceFirstSlotTableMaterial (b:=TexEpochRecordGuideSize r*b) navHigh
    let advanceSeed:=phaseSpliceView (0:Fin 4) highOut
    let advancePaid:=K*m+1
    let final:=run advance advanceSeed advancePaid
    TexEpochMeasuredBankCut cleanTable cleanSeed cleanPaid 3 ownsA ownsB ∧ cleanPaid≤(K+1)*L ∧
    TexEpochMeasuredBankCut signTable signSeed signPaid stop ownsA ownsB ∧ signPaid≤(n+k+13)*L ∧
    out.headA=A1 ∧ out.headB=sign ∧ out.tapeA=x.tapeA ∧
    (∀ z,z≠high → cleaned.tapeB z=x.tapeB z) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleaned.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)) ∧
    (lastLane=true → texEpochRecordLeftRead hg (cleaned.tapeB high)=false ∧ ∀ j,texEpochLaneGuideRead G hg (cleaned.tapeB high) j=false) ∧
    (lastLane=false → cleaned.tapeB=x.tapeB) ∧
    texEpochLaneGuideRead G hg (out.tapeB sign) (Fin.last k)=negative ∧
    (∀ z,z≠sign → out.tapeB z=cleaned.tapeB z) ∧
    (∀ z,∀ i,i≠Fin.last k→texEpochLaneGuideRead G hg (out.tapeB z) i=texEpochLaneGuideRead G hg (cleaned.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (cleaned.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (cleaned.tapeB z)) ∧
    TexEpochMeasuredBankCut highTable highSeed highPaid 7 ownsA ownsB ∧ highPaid≤(k+11)*L ∧
    TexEpochMeasuredBankCut advance advanceSeed advancePaid 3 ownsA ownsB ∧ advancePaid≤(K+1)*L ∧
    final.headA=A1+Int.ofNat (K*m) ∧ final.headB=Dp ∧ final.tapeA=x.tapeA ∧ final.tapeB=highOut.tapeB ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (final.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (final.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z) ∧
      texEpochRecordLeftRead hg (final.tapeB z)=texEpochRecordLeftRead hg (out.tapeB z) ∧
      ∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (final.tapeB z) l=texEpochLaneGuideRead G hg (out.tapeB z) l) ∧
    (∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → final.tapeB z=out.tapeB z) ∧
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (final.tapeB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (final.tapeB (Dp+Int.ofNat i))=decide (i=0)) := by
  intro n S W Bc high atHigh wLeft wHigh rect lastLane cleanTable cleanSeed cleanPaid cleaned lo hi
    signTable signSeed signPaid stop out sign Dp highTable highSeed highPaid highOut navHigh advance advanceSeed advancePaid final
  obtain ⟨cleanCut,cleanClock,signCut,signClock,aPose,bPose,sameA,ext,cleanRaw,cleanClear,cleanEcho,
    signRead,signExterior,signOther,signLeft,signRaw⟩:=texActualSelectedAnyLaneCleanupSignAtReachedMaterial
    h0 hN hw ha hA hp G hg lane negative x A1 Bp K s u m L N kp mp up uScale two header Kroom
    before order mirror reflected beforeB reflectedB atA short orderProtected mirrorEcho reflectRaw origin navHeld
    broadcastExterior reflectGuide broadcastEcho ownsA ownsB writesB leaseA atHigh wLeft wHigh rect
  have geo:=texActualEnlargedLocalArenaGeometryMaterial Bp k K s u m L lane.val kp lane.isLt mp up uScale two header
  have room : W+Int.ofNat (6*m)<high := geo.2.1
  have wBefore : W≤high := (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans (le_of_lt room)
  have stationBefore : Dp+Int.ofNat (4*L)<W :=
    Int.add_lt_add_left (Int.ofNat_lt.mpr (show 4*L<4*L+1 by omega)) Dp
  have actualClean (z : Int) (h : z≠high) : cleaned.tapeB z=reflectedB z := by
    exact (ext z h).trans (congrFun broadcastEcho z)
  obtain ⟨stationRaw,leftHeld⟩:=texActualInitialLaneStationaryToHighInputMaterial hg beforeB reflectedB
    cleaned.tapeB out.tapeB Dp W high L stationBefore wBefore stationReflect reflectGuide actualClean signRaw signLeft
  have finalLeft (z : Int) (h : W≤z) (lt : z<high) : texEpochRecordLeftRead hg (out.tapeB z)=decide (z=W) :=
    (leftHeld z (ne_of_lt lt)).trans (wLeft z h lt)
  have actualDLeft (i : Nat) (h : i≤4*L) : texEpochRecordLeftRead hg (out.tapeB (Dp+Int.ofNat i))=decide (i=0) := by
    have below : Dp+Int.ofNat i<high :=
      ((Int.add_le_add_left (Int.ofNat_le.mpr h) Dp).trans_lt stationBefore).trans_le wBefore
    exact (leftHeld _ (ne_of_lt below)).trans (stationLeft i h)
  have actualDEnd (i : Nat) (h : i≤4*L) : recordEnd (stationarySlotOld (texEpochRecordGuidePos hg)
      (out.tapeB (Dp+Int.ofNat i)))=decide (i=4*L) := by
    rw [stationRaw i h]
    exact stationEnd i h
  have wholeNow (i : Nat) (h : i<K*m) : rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (out.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m) := by
    rw [sameA,navHeld]
    exact wholeFirst i h
  obtain ⟨hCut,hClock,aCut,aClock,finalA,finalB,finalAEcho,finalBEcho,highChart,held,outside⟩:=
    texActualSelectedAnyLaneHighAdvanceAtReachedMaterial hN hw ha hA hp G hg recordEnd lane out
      A1 Bp K s u m L kp mp up uScale two header (by omega) aPose wholeNow
      ownsA ownsB writesB parentA bPose finalLeft actualDLeft actualDEnd rect
  refine ⟨cleanCut,cleanClock,signCut,signClock,aPose,bPose,sameA,ext,cleanRaw,cleanClear,cleanEcho,
    signRead,signExterior,signOther,signLeft,signRaw,hCut,hClock,aCut,aClock,finalA,finalB,finalAEcho.trans sameA,
    finalBEcho,highChart,held,outside,?_,?_⟩
  · intro i h
    exact (held _).1.trans (stationRaw i h)
  · intro i h
    exact (held _).2.1.trans (actualDLeft i h)

end TwoTapes.Physical.Preparation
