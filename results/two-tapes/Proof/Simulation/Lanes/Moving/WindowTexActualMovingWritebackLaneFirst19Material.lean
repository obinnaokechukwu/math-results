module
public import WindowTexOriginalActualMovingWritebackStartsEmission
public import WindowTexActualEmittedRuntimeMirrorFieldsMaterial
public import WindowTexActualMovingWritebackLaneBranchTableMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual first19 states of the selected sign writeback: true stationary edge/trailing path plus measured emitted-prefix runtime. The original retained tail starts only after its actual first-nonemitted stop. -/
theorem texActualMovingWritebackLaneFirst19Material {p a b k g r q : Nat}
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
    (wLeft:∀z,W≤z → z≤S → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (trailChart:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail))
    (inside:∀d≤texOriginalActualEmittedCount counts n+6*m,D0≤texWindowTemplateBAddress reverse trail d∧
      texWindowTemplateBAddress reverse trail d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (leaseB:∀z,D0≤z → z≤S → ownsB z)
    (grant:∀d≤texOriginalActualEmittedCount counts n+6*m,writesB (texWindowTemplateBAddress reverse trail d)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let shortHigh:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
    let flag:=texEpochSlotOneWindowCap (p:=p) (a:=a)
    let windowLeft:=texEpochRecordLeftRead (b:=TexOriginalSharedFrameB p b) hg
    let trailing:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
    let seekW:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) windowLeft
    let crossL:=texOriginalActualRetainedLeaveLocalWLeft (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let seekTrail:=taggedSeekTable .b .forward (fun _ : Fin (TexActualSuccessShiftA p a)=>false) trailing
    let p4:=phaseSpliceTable seekW crossL (1:Fin 2) (0:Fin 2)
    let p6:=phaseSpliceTable p4 seekW (3:Fin 4) 0
    let p8:=phaseSpliceTable p6 seekTrail (5:Fin 6) 0
    let p11:=phaseSpliceTable p8 (texOriginalResumeNextSlotLowTable low) (7:Fin 8) (0:Fin 3)
    let cycle:=texOriginalActualEmittedWriteTailTable (h:=TexActualDetectorDeepRawA a) hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse) low shortHigh
    let emit:=texOriginalActualEmittedGateTable cycle texOriginalActualEmittedWriteTailDone flag
    let T:=phaseSpliceTable p11 emit (10:Fin 11) (0:Fin 8)
    let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
    let emitPaid:=n*(K*m+3)+1
    let C:=texOriginalActualEmittedCount counts n
    let edgeAt:=texWindowTemplateBAddress reverse trail C
    let paid:=prePaid+emitPaid
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let seed:=phaseSpliceOldCfg 8 localSeed
    let y:=run T seed paid
    let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=12 ∧
    y.headA=A1+Int.ofNat ((1+n)*(K*m)) ∧ y.headB=edgeAt ∧ y.tapeA=c.tapeA ∧
    (∀ i<n,∀ t<counts i,word (y.tapeB (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))) lane=
      ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false)) ∧
    (∀ j≠lane,∀ z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,(∀ d<C,z≠texWindowTemplateBAddress reverse trail d) → y.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) := by
  intro nav low shortHigh flag windowLeft trailing seekW crossL seekTrail p4 p6 p8 p11 cycle emit T prePaid emitPaid C edgeAt paid localSeed seed y word
  have dirLive:texWindowTemplateBMotion reverse≠Motion.stay:=by cases reverse <;> decide
  have signed (z:Int)(d:Nat):signedRulerAddress z (texWindowTemplateBMotion reverse) d=texWindowTemplateBAddress reverse z d:=by
    cases reverse
    · simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
    · simp [signedRulerAddress,texWindowTemplateBMotion,texWindowTemplateBAddress,Motion.delta]
      omega
  have zero:texWindowTemplateBAddress reverse trail 0=trail:=by cases reverse <;> simp [texWindowTemplateBAddress]
  have trailRange:D0≤trail∧trail≤D0+Int.ofNat (4*L):=by
    have h:=inside 0 (Nat.zero_le _)
    rwa [zero] at h
  have nn:(0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
  have wallLe:W≤S:=by omega
  have highLe:D0+Int.ofNat (4*L)≤S:=by omega
  have pre:=texOriginalActualMovingWritebackStartsEmission D hg lane low c entry A1 D0 W S trail L K m slots mp kp
    (by omega) atA atB layout wallLe trailRange wLeft sLeft trailChart
    putFirst putLater allocatedSeed allocated allocatedOrigin guides readFirst readLater guideHeld ownsA ownsB leaseA leaseB
  let first:Configuration 11 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=⟨10,c.tapeA,c.tapeB,A1+Int.ofNat (K*m),trail⟩
  have preEarliest:∀ t<prePaid,(run p11 localSeed t).state≠10:=pre.1
  have preEnd:run p11 localSeed prePaid=first:=pre.2.1
  have preRun:TexOriginalMeasuredWriteBank p11 localSeed prePaid first ownsA ownsB:=⟨preEarliest,preEnd,pre.2.2⟩
  let x:=phaseSpliceView (0:Fin 8) first
  have sameA:x.tapeA=c.tapeA:=rfl
  have sameB:x.tapeB=c.tapeB:=rfl
  have xA:x.headA=A1+Int.ofNat (1*(K*m)):=by
    change A1+Int.ofNat (K*m)=_
    rw [Nat.one_mul]
  have xB:x.headB=trail:=rfl
  have chartX:TexActualMovingPostParentLowChartMaterial A1 slots K m low x:=by
    intro i hi t ht
    rw [sameA]
    exact chart i hi t ht
  have own(d:Nat)(hi:d≤C):ownsB (signedRulerAddress x.headB (texWindowTemplateBMotion reverse) d):=by
    rw [xB,signed]
    have h:=inside d (hi.trans (Nat.le_add_right _ _))
    exact leaseB _ h.1 (h.2.trans highLe)
  have write(d:Nat)(hi:d<C):writesB (signedRulerAddress x.headB (texWindowTemplateBMotion reverse) d):=by
    rw [xB,signed]
    exact grant d (hi.le.trans (Nat.le_add_right _ _))
  obtain ⟨ee,em,ea,eb,eHeld,eWritten,eOutside,eVisit⟩:=
    texOriginalActualEmittedRuntimeMeasured hp hd hh hr (texEpochRecordGuidePos hg) E lane (texWindowTemplateBMotion reverse)
      dirLive low shortHigh flag x rfl A1 slots 1 n K m mp kp stopLive xA chartX counts countLe
      (by rw [sameA]; exact flags) (by rw [sameA]; exact short) (by rw [sameA]; exact valid)
      ownsA ownsB writesB leaseA own write
  let eOut:=run emit x emitPaid
  have eMode:eOut.state=1:=em
  have measuredE:TexOriginalMeasuredWriteBank emit x emitPaid eOut ownsA ownsB:=⟨by rw [eMode]; exact ee,rfl,eVisit⟩
  have joined:=texOriginalMeasuredWriteBankAppend p11 emit localSeed first (0:Fin 8) eOut prePaid emitPaid (by dsimp [emitPaid]; omega)
    ownsA ownsB preRun measuredE
  rw [show first.state=10 from rfl] at joined
  have pose:y=phaseSpliceNewCfg 11 eOut:=joined.atStop
  have eA:eOut.headA=A1+Int.ofNat ((1+n)*(K*m)):=ea
  have eB:eOut.headB=edgeAt:=by
    have h:eOut.headB=signedRulerAddress x.headB (texWindowTemplateBMotion reverse) C:=eb
    rw [xB,signed] at h
    exact h
  have eTape:eOut.tapeA=c.tapeA:=eHeld.trans sameA
  have decoded:=texOriginalActualEmittedRuntimeDecodedFields hp hd hh hr (texEpochRecordGuidePos hg) E lane
    (texWindowTemplateBMotion reverse) x eOut A1 1 n K m counts eWritten eOutside
  have mirror:=texActualEmittedRuntimeMirrorFieldsMaterial hp hd hh hr (texEpochRecordGuidePos hg) E lane
    (texWindowTemplateBMotion reverse) x eOut A1 1 n K m counts eWritten eOutside
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]; exact joined
  · rw [pose]; exact congrArg (phaseSpliceNewMode 11) eMode
  · rw [pose]; exact eA
  · rw [pose]; exact eB
  · rw [pose]; exact eTape
  · intro i hi t ht
    rw [pose]
    have h:word (eOut.tapeB (signedRulerAddress x.headB (texWindowTemplateBMotion reverse) (texOriginalActualEmittedCount counts i+t))) lane=
      ((texEpochIncomingSlotDatum hp E (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false):=decoded.1 i hi t ht
    rw [xB,signed,sameA] at h
    exact h
  · intro j hj v
    rw [pose]
    exact (decoded.2.1 v j hj).trans (by rw [sameB]; rfl)
  · intro v away
    rw [pose]
    exact (eOutside v (fun d hd=>by rw [xB,signed]; exact away d hd)).trans (congrFun sameB v)
  · intro v
    rw [pose]
    exact (decoded.2.2 v).trans (by rw [sameB])
  · intro v
    rw [pose]
    exact (mirror v).trans (by rw [sameB])

end TwoTapes.Physical.Preparation
