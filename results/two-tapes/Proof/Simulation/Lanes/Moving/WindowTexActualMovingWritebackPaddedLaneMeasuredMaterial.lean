module
public import WindowTexActualMovingWritebackRawLaneMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual sign read from the original physical reserve, followed by
the selected real signed writeback branch. Control-only padding uses
the same finite map for every row and keeps both tape words. -/
theorem texActualMovingWritebackPaddedLaneMeasuredMaterial {p a b k g r q : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state=0) (A1 D0 W S trail : Int) (L K m slots n : Nat)
    (mp:0<m) (kp:0<K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atWall:c.headB=W+Int.ofNat (6*m)) (layout:W=D0+Int.ofNat (4*L)+1)
    (signAddress:S=W+Int.ofNat (8*m+1+lane.val))
    (signRead:texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)=reverse)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Nat → Nat) (countLe:∀i<n,counts i≤m)
    (putFirst putLater:Fin (TexActualSuccessShiftA p a) → Bool→ Bool→ Fin (TexActualSuccessShiftA p a))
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
    let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lo hi .right .stay true false
  let inlet:=phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
  let _read:=phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
    (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
  let readSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (lane.val+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
  let readPaid:=m+m+(m+m)+(lane.val+1)+1
  let _pos:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane false
  let _neg:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane true
  let C:=texOriginalActualEmittedCount counts n
  let edgeAt:=texWindowTemplateBAddress reverse trail C
  let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
  let emitPaid:=n*(K*m+3)+1
  let aPaid:=(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat+1+1+((W-(edgeAt+1)).toNat+1)
  let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((D0+Int.ofNat (4*L)-edgeAt).toNat+1))+(6*m+1)
  let fPaid:=6*m+1+1+((W-(edgeAt+1)).toNat+1)
  let tailPaid:=1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)
  let branchPaid:=prePaid+emitPaid+tailPaid
  let paid:=readPaid+branchPaid
  let _raw:=texOriginalActualMovingWritebackLaneTable h0 hN hw ha hA hp hd hh hr hg D E lane
  let _rawSeed:=phaseSpliceOldCfg 51 (phaseSpliceOldCfg 51 readSeed)
  let _Praw:=texOriginalActualMovingWritebackLanePositiveStop lane.val
  let _Qraw:=texOriginalActualMovingWritebackLaneNegativeStop lane.val
  let _bound:=texOriginalActualMovingWritebackLaneFits lane
  let T:=texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E lane
  let seed:Configuration (texOriginalActualMovingWritebackUniformCount k) _ _:=⟨⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let P:Fin (texOriginalActualMovingWritebackUniformCount k):=⟨texOriginalActualMovingWritebackUniformCount k-2,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩
  let Q:Fin (texOriginalActualMovingWritebackUniformCount k):=⟨texOriginalActualMovingWritebackUniformCount k-1,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩
  let y:=run T seed paid
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  (∀t<paid,(run T seed t).state≠P ∧ (run T seed t).state≠Q) ∧
  (y.state=if reverse then Q else P) ∧
  (∀t≤paid,ownsA (run T seed t).headA∧ownsB (run T seed t).headB) ∧ y.headA=A1 ∧ y.headB=W+Int.ofNat (6*m) ∧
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
  intro lo hi pair inlet read readSeed readPaid pos neg C edgeAt prePaid emitPaid aPaid rPaid fPaid tailPaid branchPaid paid raw rawSeed Praw Qraw bound T seed P Q y word
  obtain ⟨rawEarly,rawMode,rawVisits,rawA,rawB,rawEmit,rawRemain,rawOther,rawOutside,rawGuide,rawMirror,rawProtect,rawOutsideA⟩:=
    texActualMovingWritebackRawLaneMeasuredMaterial h0 hN hw ha hA hp hd hh hr hg D E lane reverse c entry A1 D0 W S trail L K m slots n
      mp kp stopLive atA atWall layout signAddress signRead firstShort counts countLe putFirst putLater allocatedSeed allocated allocatedOrigin
      guides readFirst readLater guideHeld chart flags short valid cap home wLeft sLeft wWall clear trailChart inside
      ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant
  have different:Praw≠Qraw:=texActualMovingWritebackStopsDistinctMaterial lane.val
  have hit: (run raw rawSeed paid).state=Praw∨(run raw rawSeed paid).state=Qraw:=by
    cases reverse
    · exact Or.inl rawMode
    · exact Or.inr rawMode
  obtain ⟨replay,early,_,vis⟩:=texOriginalPadTwoMeasured bound Praw Qraw different raw rawSeed paid rawEarly hit ownsA ownsB rawVisits
  let embed:=fun v:Configuration (texOriginalActualMovingWritebackLaneCount lane.val) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
    (⟨texOriginalPadTwoMode bound Praw Qraw v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩:Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
  let rawZero:Fin (texOriginalActualMovingWritebackLaneCount lane.val):=⟨0,by unfold texOriginalActualMovingWritebackLaneCount; omega⟩
  have p0:rawZero≠Praw:=by
    intro eq
    have v:=congrArg Fin.val eq
    dsimp [rawZero,Praw,texOriginalActualMovingWritebackLanePositiveStop,phaseSpliceOldMode,phaseSpliceNewMode] at v
    omega
  have n0:rawZero≠Qraw:=by
    intro eq
    have v:=congrArg Fin.val eq
    dsimp [rawZero,Qraw,texOriginalActualMovingWritebackLaneNegativeStop,phaseSpliceNewMode] at v
    omega
  have rawMode0:rawSeed.state=rawZero:=by
    apply Fin.ext
    change c.state.val=0
    exact congrArg Fin.val entry
  have same:embed rawSeed=seed:=by
    change (⟨texOriginalPadTwoMode bound Praw Qraw rawSeed.state,c.tapeA,c.tapeB,c.headA,c.headB⟩:
      Configuration (texOriginalActualMovingWritebackUniformCount k) _ _)=_
    rw [rawMode0]
    rw [show texOriginalPadTwoMode bound Praw Qraw rawZero=(⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)) by
      unfold texOriginalPadTwoMode
      rw [ite_eq_right p0,ite_eq_right n0]]
  change ∀ t≤paid,run T (embed rawSeed) t=embed (run raw rawSeed t) at replay
  change ∀ t<paid,(run T (embed rawSeed) t).state≠P∧(run T (embed rawSeed) t).state≠Q at early
  change ∀ t≤paid,ownsA (run T (embed rawSeed) t).headA∧ownsB (run T (embed rawSeed) t).headB at vis
  rw [same] at replay early vis
  have pose:y=embed (run raw rawSeed paid):=replay paid le_rfl
  refine ⟨early,?_,vis,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    change texOriginalPadTwoMode bound Praw Qraw (run raw rawSeed paid).state=_
    rw [rawMode]
    cases reverse
    · change texOriginalPadTwoMode bound Praw Qraw Praw=P
      unfold texOriginalPadTwoMode
      rw [ite_eq_left rfl]
    · change texOriginalPadTwoMode bound Praw Qraw Qraw=Q
      unfold texOriginalPadTwoMode
      rw [ite_eq_right (Ne.symm different),ite_eq_left rfl]
  · rw [pose]; exact rawA
  · rw [pose]; exact rawB
  · intro i hi t ht; rw [pose]; exact rawEmit i hi t ht
  · intro i hi; rw [pose]; exact rawRemain i hi
  · intro j hj z; rw [pose]; exact rawOther j hj z
  · intro z hz; rw [pose]; exact rawOutside z hz
  · intro z; rw [pose]; exact rawGuide z
  · intro z; rw [pose]; exact rawMirror z
  · intro z; rw [pose]; exact rawProtect z
  · intro z hz; rw [pose]; exact rawOutsideA z hz

end TwoTapes.Physical.Preparation
