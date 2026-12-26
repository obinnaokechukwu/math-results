module
public import WindowTexActualMovingPostWallFromResetMaterial
public import WindowTexActualAllMovingWritebackMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual literal fixed wall bank run immediately from the
real countdown endpoint. No supplied future configuration. -/
def texActualConcreteMovingPostWallReachedMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (W:Int) (m:Nat) :
    Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let post:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
  let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
  let z:=phaseSpliceView (0:Fin 2) mid
  run post.wall (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 z))))
    ((z.headB-W).toNat+1+1+1+1+(6*m+1))

/-- The actual full original all-moving writeback begins from the
same reached reset→wall configuration. A source chart is preserved
through both phases, and original W source words are protected by the
actual far arithmetic strip and the one stationary cue clear. -/
theorem texActualMovingPostWritebackFromWallMaterial {p a b k g r q : Nat} (hk:0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (base : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 ALo D0 W : Int) (u:Nat) (trail:Fin k → Int) (L K m slots n : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=base.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Fin k → Nat → Nat) (countLe:∀lane i,i<n → counts lane i≤m)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a))
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (allocated:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (allocatedOrigin:allocatedSeed.headA=A1)
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed slots allocated)
    (readFirst:∀y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putFirst y l h)))=l)
    (readLater:∀y l h,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (putLater y l h)))=l)
    (guideHeld:∀z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (base.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) base)
    (flags:∀i≤n,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (base.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (station:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L)))
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d))
    (near:W≤ALo) (arithAway:W+Int.ofNat (6*m)<ALo)
    (resetA:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).headA=A1)
    (resetB:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).headB=ALo)
    (resetTapeA:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).tapeA=base.tapeA)
    (resetHeld:let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
      let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,G.oldWord (mid.tapeB v)=G.oldWord (base.tapeB v))
    (resetOutside:let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,(∀ i<u,v≠ALo+Int.ofNat i) → mid.tapeB v=base.tapeB v)
    (leftReset:∀ v,W≤v → v≤ALo → texEpochRecordLeftRead hg (base.tapeB v)=decide (v=W))
    (wallPark:ownsA A1)
    (wallLease:∀ v,D0≤v → (v≤ALo∨v≤W+Int.ofNat (6*m)) → ownsB v)
    (wallGrant:writesB (D0+Int.ofNat (4*L))) :
    let _mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
    let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
    let c:=phaseSpliceView (⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)) wallOut
    let T:=texOriginalActualAllMovingWritebackTable (b:=TexFixedArithRaw b) hk h0 hN hw ha hA hp hd hh hr hg D E
  let cost:=fun j:Fin k=>texOriginalActualMovingWritebackLanePaid j.val m K L n A1 D0 W (trail j) (reverse j) (counts j)
  let paid:=texActualLaneClockMaterial cost k
  let seed:=texActualFixedLanePrefixSeedMaterial c (k-1)
  let R:=run T seed
  let y:=R paid
  let P:=texOriginalActualAllMovingWritebackPositiveStop k
  let Q:=texOriginalActualAllMovingWritebackNegativeStop k
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  let Emit:=fun (j:Fin k) (i t:Nat)=>texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) i+t)
  let Remain:=fun (j:Fin k) (i:Nat)=>texWindowTemplateBAddress (reverse j) (texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) n)) i
  (∀t<paid,(R t).state≠P∧(R t).state≠Q)∧(y.state=P∨y.state=Q)∧
  (∀t≤paid,ownsA (R t).headA∧ownsB (R t).headB)∧y.headA=A1∧y.headB=W+Int.ofNat (6*m)∧
  (∀j:Fin k,∀i<n,∀t<counts j i,word (y.tapeB (Emit j i t)) j=
     ((texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) j).1,false))∧
  (∀j:Fin k,∀i≤6*m,word (y.tapeB (Remain j i)) j=word (base.tapeB (W+Int.ofNat i)) j)∧
  (∀z,z<D0∨D0+Int.ofNat (4*L)<z → y.tapeB z=c.tapeB z)∧
  (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z))∧
  (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)))∧
  (∀z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z))∧
  (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z) := by
  intro mid wallOut c T cost paid seed R y P Q word Emit Remain
  obtain ⟨_,_,wA,wB,wTape,wClear,wOff,wOther,wLeftSame,wRaw⟩:=
    texActualMovingPostWallFromResetMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 ALo D0 W L m mp
      layout near resetA resetB resetHeld leftReset wWall station ownsA ownsB writesB wallPark wallLease wallGrant
  have aSame:c.tapeA=base.tapeA:=wTape.trans resetTapeA
  have aAt:c.headA=A1:=wA.trans resetA
  have bAt:c.headB=W+Int.ofNat (6*m):=wB
  have normalized(v:Int):=texActualConcreteCountdownNormalizedObserversMaterial hk hg b0 hc hb hp hB hd hh hr E
    (mid.tapeB v) (base.tapeB v) (resetHeld v)
  have samePayload(v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (mid.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (base.tapeB v):=
    (normalized v).2.2.2.2.2.1
  have sameGuide(v:Int)(j:Fin (k+1)):texEpochLaneGuideRead D hg (mid.tapeB v) j=texEpochLaneGuideRead D hg (base.tapeB v) j:=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [samePayload v]
  have leftSame(v:Int):texEpochRecordLeftRead hg (c.tapeB v)=texEpochRecordLeftRead hg (base.tapeB v):=
    (wLeftSame v).trans ((normalized v).2.2.2.2.1)
  have laterGuide(v:Int)(j:Fin (k+1))(h:W≤v):texEpochLaneGuideRead D hg (c.tapeB v) j=texEpochLaneGuideRead D hg (base.tapeB v) j:=by
    have ne:v≠D0+Int.ofNat (4*L):=by omega
    have eq:c.tapeB v=mid.tapeB v:=wOff v ne
    rw [eq]
    exact sameGuide v j
  have trailSame(lane:Fin k)(v:Int):texEpochLaneGuideRead D hg (c.tapeB v) lane.castSucc=texEpochLaneGuideRead D hg (base.tapeB v) lane.castSucc:=by
    have ne:lane.castSucc≠Fin.last k:=by
      intro eq
      have h:=congrArg Fin.val eq
      change lane.val=k at h
      exact (Nat.ne_of_lt lane.isLt) h
    exact (wOther v lane.castSucc ne).trans (sameGuide v lane.castSucc)
  have sourceW(i:Nat)(hi:i≤6*m):c.tapeB (W+Int.ofNat i)=base.tapeB (W+Int.ofNat i):=by
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have first:c.tapeB (W+Int.ofNat i)=mid.tapeB (W+Int.ofNat i):=wOff _ (by omega)
    have second:mid.tapeB (W+Int.ofNat i)=base.tapeB (W+Int.ofNat i):=by
      apply resetOutside
      intro d hd eq
      have dl:(0:Int)≤Int.ofNat d:=Int.ofNat_le.mpr (Nat.zero_le _)
      have il:Int.ofNat i≤Int.ofNat (6*m):=Int.ofNat_le.mpr hi
      omega
    exact first.trans second
  have chartNow:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c:=by
    intro i hi t ht
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)
    rw [aSame]
    exact chart i hi t ht
  have result:=texActualAllMovingWritebackMeasuredMaterial (b:=TexFixedArithRaw b) hk h0 hN hw ha hA hp hd hh hr hg D E reverse c rfl A1 D0 W trail L K m slots n
    mp Kp stopLive aAt bAt layout
    (fun lane=>by
      have nn:(0:Int)≤Int.ofNat (8*m+1+lane.val):=Int.ofNat_le.mpr (Nat.zero_le _)
      exact (laterGuide _ (Fin.last k) (by omega)).trans (signRead lane))
    (by rw [aSame]; exact firstShort) counts countLe putFirst putLater allocatedSeed allocated allocatedOrigin guides readFirst readLater
    (by rw [aSame]; exact guideHeld) chartNow
    (by rw [aSame]; exact flags) (by rw [aSame]; exact short) (by rw [aSame]; exact valid)
    (by rw [aSame]; exact cap) (by rw [aSame]; exact home)
    (fun lane v lo hi=>(leftSame v).trans (wLeft lane v lo hi))
    (fun v lo hi=>(leftSame v).trans (sLeft v lo hi))
    (fun v lo hi=>(laterGuide v (Fin.last k) lo).trans (wWall v lo hi))
    wClear
    (fun lane v lo hi=>(trailSame lane v).trans (trailChart lane v lo hi))
    inside ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant
  obtain ⟨first,term,visited,aa,bb,em,rm,ext,outer,raw,prot,off⟩:=result
  refine ⟨first,term,visited,aa,bb,?_,?_,ext,outer,raw,prot,off⟩
  · intro lane i hi t ht
    exact (em lane i hi t ht).trans (congrArg (fun w:Fin (TexActualSuccessShiftA p a)=>
      ((texEpochIncomingSlotDatum hp E w lane).1,false)) (congrFun aSame _))
  · intro lane i hi
    exact (rm lane i hi).trans (congrArg (fun w=>word w lane) (sourceW i hi))

end TwoTapes.Physical.Preparation
