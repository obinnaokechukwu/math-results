module
public import WindowTexActualMovingWritebackLaneFirst19Material
public import WindowTexActualMovingWritebackTailAfter19Material
public import WindowTexActualMovingWritebackLane51AssociationMaterial
public import WindowTexActualMovingWritebackLane51BFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Full original signed 51-state moving lane writeback, with the actual
emitted runtime and the physically reached retained W tail. The literal
left-associated original table is conserved by the proved all-row
association. All paid visits and the original endpoint fields come
from the same run, not separately postulated charts. -/
theorem texActualMovingWritebackLaneBranchMeasuredMaterial {p a b k g r q : Nat}
    (h0:0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (A1 D0 W S trail : Int) (L K m slots n : Nat)
    (mp:0<m) (kp:0<K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atB:c.headB=S) (layout:W=D0+Int.ofNat (4*L)+1) (Sbound:W+Int.ofNat (6*m)≤S)
    (counts:Nat → Nat) (countLe:∀i<n,counts i≤m)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocated:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (allocatedOrigin:allocatedSeed.headA=A1)
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed slots allocated)
    (readFirst:∀y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putFirst y l h)))=l)
    (readLater:∀y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putLater y l h)))=l)
    (guideHeld:∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c)
    (flags:∀i≤n,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (wLeft:∀z,W≤z → z≤S → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (trailChart:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail))
    (inside:∀d≤texOriginalActualEmittedCount counts n+6*m,D0≤texWindowTemplateBAddress reverse trail d∧
      texWindowTemplateBAddress reverse trail d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀z,D0≤z → z≤S → ownsB z)
    (grant:∀d≤texOriginalActualEmittedCount counts n+6*m,writesB (texWindowTemplateBAddress reverse trail d)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let origin:=texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
    let shortHigh:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let flag:=texEpochSlotOneWindowCap (p:=p) (a:=a)
    let windowLeft:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
    let trailing:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let edge:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let crossL:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let crossR:=texOriginalActualRetainedLeaveStationaryEdge (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) trailing
    let p4:=phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
    let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
    let p11:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
    let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse) low shortHigh
    let emit:=texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag
    let stamp:=texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg true
    let homeA:=taggedSeekTable .a .reverse origin (fun _ : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>false)
    let seekWL:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let findW:=phaseSpliceTable (phaseSpliceTable homeA crossR (1:Fin 2) (0:Fin 2)) seekWL (3:Fin 4) (0:Fin 2)
    let capture:=texActualDetectorSignedCaptureTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr E lane hg false texEpochSlotOneWindowCap
    let rewind:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) origin .left .stay false
    let prepare:=phaseSpliceTable capture rewind (1:Fin 2) (0:Fin 2)
    let findEdge:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) edge
    let returnBank:=phaseSpliceTable (phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)) findEdge (3:Fin 4) (0:Fin 2)
    let prepReturn:=phaseSpliceTable prepare returnBank (3:Fin 4) (0:Fin 6)
    let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
    let retained:=phaseSpliceTable prepReturn deposit (9:Fin 10) (0:Fin 2)
    let consume:=phaseSpliceTable (texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a) edge reverse)
      (texOriginalActualStationaryEdgeTable (a:=TexActualSuccessShiftA p a) D hg false) (1:Fin 2) (0:Fin 2)
    let wallSeek:=texOriginalActualShiftChildRightSeek (a:=TexActualSuccessShiftA p a) edge
    let _p19:=phaseSpliceTable p11 emit (10:Fin 11) (0:Fin 8)
    let p8t:=phaseSpliceTable stamp findW (1:Fin 2) (0:Fin 6)
    let p20t:=phaseSpliceTable p8t retained (7:Fin 8) (0:Fin 12)
    let p24t:=phaseSpliceTable p20t consume (19:Fin 20) (0:Fin 4)
    let p30t:=phaseSpliceTable p24t findW (23:Fin 24) (0:Fin 6)
    let _tail:=phaseSpliceTable p30t wallSeek (29:Fin 30) (0:Fin 2)
    let T:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
    let emitPaid:=n*(K*m+3)+1
    let C:=texOriginalActualEmittedCount counts n
    let edgeAt:=texWindowTemplateBAddress reverse trail C
    let aPaid:=(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat+1+1+((W-(edgeAt+1)).toNat+1)
    let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((D0+Int.ofNat (4*L)-edgeAt).toNat+1))+(6*m+1)
    let fPaid:=6*m+1+1+((W-(edgeAt+1)).toNat+1)
    let tailPaid:=1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)
    let paid:=prePaid+emitPaid+tailPaid
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let seed:=phaseSpliceOldCfg 32 (phaseSpliceOldCfg 8 localSeed)
    let y:=run T seed paid
    let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=50 ∧ y.headA=A1 ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀i<n,∀t<counts i,word (y.tapeB (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))) lane=
        ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false)) ∧
    (∀i≤6*m,word (y.tapeB (texWindowTemplateBAddress reverse edgeAt i)) lane=word (c.tapeB (W+Int.ofNat i)) lane) ∧
    (∀j≠lane,∀z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀z,(∀d≤C+6*m,z≠texWindowTemplateBAddress reverse trail d) → y.tapeB z=c.tapeB z) ∧
    (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z) := by
  intro nav low origin shortHigh flag windowLeft trailing edge seekW crossL crossR seekTrail p4 p6 p8 p11 cycle emit stamp homeA seekWL findW capture rewind prepare findEdge returnBank prepReturn deposit retained consume wallSeek p19 p8t p20t p24t p30t tail T prePaid emitPaid C edgeAt aPaid rPaid fPaid tailPaid paid localSeed seed y word
  obtain ⟨midRun,midMode,midA,midB,midHeld,midData,midOther,midOutside,midPayload,midMirror⟩:=
    texActualMovingWritebackLaneFirst19Material hN hw ha hA hp hd hh hr hg D E lane reverse c entry A1 D0 W S trail L K m slots n
      mp kp stopLive atA atB layout Sbound counts countLe putFirst putLater allocatedSeed allocated allocatedOrigin guides
      readFirst readLater guideHeld chart flags short valid wLeft sLeft trailChart inside ownsA ownsB writesB leaseA leaseB grant
  let mid:=run p19 (phaseSpliceOldCfg 8 localSeed) (prePaid+emitPaid)
  let z:=phaseSpliceView (0:Fin 2) mid
  have zA:z.headA=A1+Int.ofNat ((1+n)*(K*m)):=midA
  have zB:z.headB=edgeAt:=midB
  have zHeld:z.tapeA=c.tapeA:=midHeld
  have zPayload(v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (z.tapeB v)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB v):=midPayload v
  have ta:=texActualMovingWritebackTailAfter19Material h0 hN hw ha hA hp hd hh hr hg D E lane reverse
    z rfl c A1 D0 W S trail L m K n mp counts layout Sbound zA zB zHeld zPayload inside
    home cap wLeft sLeft wWall clear ownsA ownsB writesA writesB homeLease stageGrant leaseB grant
  rw [zA,zB] at ta
  obtain ⟨tailRun,tailMode,tailA,tailB,tailData,tailOther,tailOutside,tailMirror,tailPayload,tailProtect,tailOutsideA⟩:=ta
  let out:=run tail (phaseSpliceView (0:Fin 32) mid) tailPaid
  have firstMeasured:TexOriginalMeasuredWriteBank p19 (phaseSpliceOldCfg 8 localSeed) (prePaid+emitPaid) mid ownsA ownsB:=midRun
  have lastMeasured:TexOriginalMeasuredWriteBank tail (phaseSpliceView (0:Fin 32) mid) tailPaid out ownsA ownsB:=tailRun
  have positive:0<tailPaid:=by dsimp [tailPaid]; omega
  have joined:=texOriginalMeasuredWriteBankAppend p19 tail (phaseSpliceOldCfg 8 localSeed) mid
    (0:Fin 32) out (prePaid+emitPaid) tailPaid positive ownsA ownsB firstMeasured lastMeasured
  have modeMid:mid.state=(12:Fin 19):=midMode
  rw [modeMid] at joined
  have actualT:T=phaseSpliceTable p19 tail (12:Fin 19) (0:Fin 32):=
    texActualMovingWritebackLane51AssociationMaterial p19 stamp findW retained consume findW wallSeek
  rw [←actualT] at joined
  have pose:y=phaseSpliceNewCfg 19 out:=joined.atStop
  let glyphAt:=fun i t=>(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1
  have fields:=texActualMovingWritebackLane51BFieldsMaterial reverse trail D0 W L m n counts lane word glyphAt c.tapeB mid.tapeB out.tapeB layout inside
    midData midOther midOutside tailData tailOther tailOutside
  have mHeld:mid.tapeA=c.tapeA:=midHeld
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    exact joined
  · rw [pose]
    exact congrArg (phaseSpliceNewMode 19) tailMode
  · rw [pose]
    exact tailA
  · rw [pose]
    exact tailB
  · intro i hi t ht
    rw [pose]
    exact fields.1 i hi t ht
  · intro i hi
    rw [pose]
    exact fields.2.1 i hi
  · intro j hj v
    rw [pose]
    exact fields.2.2.1 j hj v
  · intro v hv
    rw [pose]
    exact fields.2.2.2 v hv
  · intro v
    rw [pose]
    exact (tailPayload v).trans (midPayload v)
  · intro v
    rw [pose]
    exact (tailMirror v).trans (midMirror v)
  · intro v
    rw [pose]
    exact (tailProtect v).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun mHeld v))
  · intro v hv
    rw [pose]
    exact (tailOutsideA v hv).trans (congrFun mHeld v)

end TwoTapes.Physical.Preparation
