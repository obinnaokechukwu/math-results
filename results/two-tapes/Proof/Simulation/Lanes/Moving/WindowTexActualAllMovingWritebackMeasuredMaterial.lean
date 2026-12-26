module
public import WindowTexActualAllMovingWritebackAdvanceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original all-moving writeback of the fixed physical logical
lanes, from one reached predecessor tape. Exact lane-clock sum,
both terminal exclusions and visits, emitted and retained records,
complete guide/mirror protection and physical exterior are from
the same literal fixed table run. -/
theorem texActualAllMovingWritebackMeasuredMaterial {p a b k g r q : Nat} (hk:0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (c : Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state.val=0) (A1 D0 W : Int) (trail:Fin k → Int) (L K m slots n : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atWall:c.headB=W+Int.ofNat (6*m)) (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Fin k → Nat → Nat) (countLe:∀lane i,i<n → counts lane i≤m)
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
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d)) :
    let T:=texOriginalActualAllMovingWritebackTable hk h0 hN hw ha hA hp hd hh hr hg D E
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
     ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) j).1,false))∧
  (∀j:Fin k,∀i≤6*m,word (y.tapeB (Remain j i)) j=word (c.tapeB (W+Int.ofNat i)) j)∧
  (∀z,z<D0∨D0+Int.ofNat (4*L)<z → y.tapeB z=c.tapeB z)∧
  (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z))∧
  (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)))∧
  (∀z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z))∧
  (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z) := by
  intro T cost paid seed R y P Q word Emit Remain
  let qn:=texOriginalActualMovingWritebackUniformCount k
  let pStop:Fin qn:=⟨qn-2,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
  let nStop:Fin qn:=⟨qn-1,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
  let launch:Fin qn:=⟨0,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
  let banks:=fun j:Fin k=>texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E j
  let start:=texActualLaneStartMaterial banks launch cost c
  let State:=fun (j:Nat)(x:Configuration qn (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))=>
    TexActualAllMovingWritebackPrefixMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c j x
  have step(lane:Fin k)(x:Configuration qn (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))(inv:State lane.val x):
      let out:=run (banks lane) x (cost lane)
      (∀t<cost lane,(run (banks lane) x t).state≠pStop∧(run (banks lane) x t).state≠nStop)∧
      (out.state=pStop∨out.state=nStop)∧
      (∀t≤cost lane,ownsA (run (banks lane) x t).headA∧ownsB (run (banks lane) x t).headB)∧
      State (lane.val+1) (phaseSpliceView launch out) :=
    texActualAllMovingWritebackAdvanceMaterial h0 hN hw ha hA hp hd hh hr hg D E reverse c A1 D0 W trail L K m slots n
      mp Kp stopLive layout signRead firstShort counts countLe putFirst putLater allocatedSeed allocated allocatedOrigin guides
      readFirst readLater guideHeld chart flags short valid cap home wLeft sLeft wWall clear trailChart inside
      ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant lane x inv
  have causal:∀j≤k,State j (start j):=by
    intro j
    induction j with
    | zero=>
      intro _
      exact texActualAllMovingWritebackPrefixInitialMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c entry atA atWall
    | succ j ih=>
      intro hj
      have lt:j<k:=by omega
      let lane:Fin k:=⟨j,lt⟩
      have h:State (j+1) (phaseSpliceView launch (run (banks lane) (start j) (cost lane))):=
        (step lane (start j) (ih (by omega))).2.2.2
      change State (j+1) (texActualLaneStartMaterial banks launch cost c (j+1))
      rw [texActualLaneStartMaterial,dite_eq_left lt]
      exact h
  have each(j:Fin k):=step j (start j.val) (causal j.val j.isLt.le)
  have measured:∀j:Fin k,let Qrun:=run (banks j) (start j.val)
      ((Qrun (cost j)).state=pStop∨(Qrun (cost j)).state=nStop)∧
      (∀t<cost j,(Qrun t).state≠pStop∧(Qrun t).state≠nStop)∧
      (∀t≤cost j,ownsA (Qrun t).headA∧ownsB (Qrun t).headB):=fun j=>⟨(each j).2.1,(each j).1,(each j).2.2.1⟩
  have positive:∀j,0<cost j:=by
    intro j
    dsimp [cost,texOriginalActualMovingWritebackLanePaid]
    omega
  have lastLt:k-1<k:=by omega
  have nEq:k-1+1=k:=by omega
  have paidEq:texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1):=congrArg (texActualLaneClockMaterial cost) nEq.symm
  let j:Fin k:=⟨k-1,lastLt⟩
  obtain ⟨pose,term,early,visits⟩:=texActualFixedLanePrefixMeasuredMaterial banks pStop nStop launch cost positive c ownsA ownsB measured (k-1) lastLt
  let out:=run (banks j) (start j.val) (cost j)
  have endExact:y=phaseSpliceNewCfg (qn*(k-1)) out:=by
    change run T seed (texActualLaneClockMaterial cost k)=_
    rw [paidEq]
    exact pose
  have final:State (j.val+1) (phaseSpliceView launch out):=(each j).2.2.2
  obtain ⟨_,a,b,em,rm,_,ext,g,r,p,aOut⟩:=final
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact early t (by rw [nEq]; exact ht)
  · change (run T seed (texActualLaneClockMaterial cost k)).state=P∨(run T seed (texActualLaneClockMaterial cost k)).state=Q
    rw [paidEq]
    exact term
  · intro t ht
    exact visits t (by rw [nEq]; exact ht)
  · rw [endExact]; exact a
  · rw [endExact]; exact b
  · intro lane i hi t ht
    rw [endExact]
    exact em lane (by dsimp [j]; omega) i hi t ht
  · intro lane i hi
    rw [endExact]
    exact rm lane (by dsimp [j]; omega) i hi
  · rw [endExact]; exact ext
  · rw [endExact]; exact g
  · rw [endExact]; exact r
  · rw [endExact]; exact p
  · rw [endExact]; exact aOut

end TwoTapes.Physical.Preparation
