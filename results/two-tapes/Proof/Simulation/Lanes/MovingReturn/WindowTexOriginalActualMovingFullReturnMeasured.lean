module
public import WindowTexActualMovingReturnPriorMeasuredMaterial
public import WindowTexOriginalActualAllMovingReturnMeasured
public import WindowTexActualSingleToTwinMeasuredJoinMaterial
public import WindowTexActualAllMovingReturnMirrorRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed whole code2 moving return, actual measured
readback+reanchor entrance and actual all signed returned lanes.
The retained strict-child virtual record is the genuine contiguous
m-step source run, not an assumed final W chart. -/
theorem texOriginalActualMovingFullReturnMeasured {K p a b k g r : Nat} (hk : 0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)  →  Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)  →  Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj W Bc B0 : Int) (e m n : Nat) (mp : 0<m) (ep : e≤m) (room : 8≤K)
    (large : 10+k≤n) (atA : c.headA=Aj) (atBc : c.headB=Bc)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0  →  H.token (c.tapeB Bc)=false))
    (head : Fin k  →  Nat) (sign : Fin k  →  Bool) (center : Fin k  →  Int)
    (v out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start : Nat)
    (rows : List (Fin k  →  Fin g)) (actual : texActualVirtualRun source m start v=some (out,rows))
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
    (oldW : ∀ l i,i≤6*m  →  texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
        decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l)))
    (parentCues : ∀ l z,W≤z  →  z<Bc  →  texEpochLaneGuideRead D hg (c.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m)))
    (signChart : ∀ l,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (childColumns : ∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j=
      (out.data j (v.head j+Int.ofNat i-Int.ofNat (2*m)),decide (v.head j+Int.ofNat i-Int.ofNat (2*m)=out.head j)))
    (ownsA ownsB writesA writesB : Int  →  Prop)
    (leaseA : ∀ i<K*m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i))
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (corridor : ∀ z,W≤z  →  z≤Bc+Int.ofNat e+Int.ofNat (4*m)  →  ownsB z)
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i))
    (guideGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    let low:=fun w=>rulerLowBit (short w)
    let high:=fun w=>rulerHighBit (short w)
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let _readback:=texOriginalActualMovingReturnReadbackTable (K:=K) h0 hN hw ha hA hp hd hh hr hg D loB hiB
    let _reanchor:=texOriginalActualMovingReturnInitialReanchorTable (b:=TexOriginalSharedFrameB p b) D hg ⟨0,hk⟩ slotLow
    let q:=texOriginalMovingReturnUniformCount k
    let _all:=texOriginalActualAllMovingReturnTable hk hp hd hh hr hg D E low high slotLow
    let T:=texOriginalActualMovingFullReturnTable (K:=K) hk h0 hN hw ha hA hp hd hh hr hg D E loB hiB
    let prefixPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2+(2+(4*m+2)+(4*m+1+2))
    let readPaid:=prefixPaid+(max e 1+(4*m+1))
    let limit:=Bc+Int.ofNat e+Int.ofNat (4*m)
    let firstLane : Fin k:=⟨0,hk⟩
    let cue:=W+Int.ofNat (if sign firstLane then head firstLane+2*m else head firstLane-2*m)
    let reacPaid:=(limit-cue).toNat+1+(4*m+1+((W+Int.ofNat (6*m)-cue).toNat+1))
    let seedRead:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)))
    let R:=run T (phaseSpliceOldCfg (q*(k-1+1)) (phaseSpliceOldCfg 6 seedRead))
    let cost:=fun j : Fin k=>texActualMovingReturnLaneCostMaterial W m (head j) j.val (sign j)
    let paid:=readPaid+reacPaid+texActualLaneClockMaterial cost k
    let y:=R paid
    paid≤(2*K+n+45)*m+4+k*(26*m+2*k+8) ∧
    (∀ l,0<cost l) ∧
    (∀ t<paid,(R t).state≠texOriginalActualMovingFullReturnPositiveStop K k ∧
        (R t).state≠texOriginalActualMovingFullReturnNegativeStop K k) ∧
      (y.state=texOriginalActualMovingFullReturnPositiveStop K k ∨ y.state=texOriginalActualMovingFullReturnNegativeStop K k) ∧
      y.headA=Aj ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (center l) m (sign l) i;
        texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) l=
          (out.data l z,decide (z=out.head l))) ∧
    (∀ l : Fin k,∀ z,W≤z → z≤limit → texEpochLaneGuideRead D hg (y.tapeB z) l.castSucc=false) ∧
    (∀ z,z<Bc ∧ (z<W ∨ W+Int.ofNat (6*m)<z) → y.tapeB z=c.tapeB z) ∧
    (∀ z,z<Bc → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,Bc≤z → texActualMovingHeaderLetterMaterial hd hr hg (y.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (c.tapeB z)) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,consumedPackedKeepB h0 (nav (y.tapeA z))=consumedPackedKeepB h0 (nav (c.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠Aj+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ i<K*m,let w:=y.tapeA (Aj+Int.ofNat i);
        slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
        texSelectedAllocatorRawOrigin h0 (nav w)=false ∧ low w=decide (i=0) ∧ high w=decide (i+1=m)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro nav short low high slotLow readback reanchor q all T prefixPaid readPaid limit firstLane cue reacPaid seedRead R cost paid y
  let readStop:=run readback seedRead readPaid
  let reStop : Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
    ⟨phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)),readStop.tapeA,readStop.tapeB,Aj,W+Int.ofNat (6*m)⟩
  let prior:=phaseSpliceTable readback reanchor (phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2))) (0:Fin 6)
  let priorStop:=phaseSpliceNewCfg (texOriginalActualMovingReturnReadbackCount K) reStop
  let base : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) := phaseSpliceView ⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩ priorStop
  obtain ⟨priorMeasured,oldNow,allCues,signsNow,limitChart,shortNow,slot,cap,wallNow,stage,readParent,readHeader,readLeft,readPermanent,readOff,readFlags,priorBound⟩ :=
    texActualMovingReturnPriorMeasuredMaterial (K:=K) hk h0 hN hw ha hA hp hd hh hr hg D E loB hiB c entry Aj W Bc B0
      e m n mp ep room large atA atBc layout alignment ruler header head sign center v out within headValue oldW parentCues signChart wall
      childColumns ownsA ownsB writesA writesB leaseA leaseB cross headerLease headerGrant corridor recordGrant
  have widthPos : 4*m<K*m := by have le:8*m≤K*m:=Nat.mul_le_mul_right m room; omega
  have wBefore : W+Int.ofNat (6*m)<Bc := by
    rw [layout]
    have le : 12*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have bound : 6*m<(n+2)*m := by omega
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) W
  obtain ⟨laneBound,positive,finalChart,finalWords,finalZero,finalHit,finalEarly,finalVisits⟩ :=
    texOriginalActualAllMovingReturnMeasured hp hd hh hr hg D E low high slotLow Aj W limit m mp head sign center v out
      source start rows actual base hk rfl rfl rfl oldNow allCues within headValue signsNow limitChart shortNow slot cap wallNow stage
      ownsA ownsB writesB writesB (fun i hi=>(leaseA i (by omega)).1)
      (fun l z lo hi=>corridor z lo (hi.trans (limitChart l))) guideGrant guideGrant
  let lastSeed:=texActualFixedLanePrefixSeedMaterial base (k-1)
  let lastPaid:=texActualLaneClockMaterial cost k
  let ending:=run all lastSeed lastPaid
  let P : Fin q := ⟨q-2,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  let N : Fin q := ⟨q-1,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  let posStop := phaseSpliceNewMode (q*(k-1)) P
  let neg := phaseSpliceNewMode (q*(k-1)) N
  have qpos:0<q:=by unfold q texOriginalMovingReturnUniformCount; omega
  let launch : Fin (q*(k-1+1)) := ⟨0,Nat.mul_pos qpos (Nat.succ_pos _)⟩
  have lastSeedExact : phaseSpliceView launch priorStop=lastSeed :=
    texActualFixedLaneSeedZeroFromPhysicalMaterial qpos priorStop (k-1)
  have positiveLast : 0<lastPaid := by
    have lastEq : k-1+1=k := by omega
    have clockEq : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
      congrArg (texActualLaneClockMaterial cost) lastEq.symm
    change 0<texActualLaneClockMaterial cost k
    rw [clockEq,texActualLaneClockMaterial,dite_eq_left (by omega : k-1<k)]
    have pp : 0<cost ⟨k-1,by omega⟩ := positive ⟨k-1,by omega⟩
    omega
  have hit : (run all (phaseSpliceView launch priorStop) lastPaid).state=posStop ∨
      (run all (phaseSpliceView launch priorStop) lastPaid).state=neg := by
    rw [lastSeedExact]; exact finalHit
  have early : ∀ t<lastPaid,(run all (phaseSpliceView launch priorStop) t).state≠posStop ∧
      (run all (phaseSpliceView launch priorStop) t).state≠neg := by
    rw [lastSeedExact]; exact finalEarly
  have visits : ∀ t≤lastPaid,ownsA (run all (phaseSpliceView launch priorStop) t).headA ∧
      ownsB (run all (phaseSpliceView launch priorStop) t).headB := by
    rw [lastSeedExact]; exact finalVisits
  obtain ⟨joinedEarly,joinedAt,joinedMode,joinedVisits⟩ :=
    texActualSingleToTwinMeasuredJoinMaterial prior all (phaseSpliceOldCfg 6 seedRead) priorStop launch posStop neg
      (readPaid+reacPaid) lastPaid positiveLast ownsA ownsB priorMeasured hit early visits
  have endExact : y=phaseSpliceNewCfg (texOriginalActualMovingReturnReadbackCount K+6) ending := by
    change R paid=_
    have h:=joinedAt
    rw [lastSeedExact] at h
    exact h
  have bound : paid≤(2*K+n+45)*m+4+k*(26*m+2*k+8) := Nat.add_le_add priorBound laneBound
  refine ⟨bound,positive,joinedEarly,joinedMode,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,joinedVisits⟩
  · rw [endExact]; exact finalChart.a
  · rw [endExact]; exact finalChart.b
  · intro l i hi; rw [endExact]; exact finalWords l i hi
  · intro l z lo hi; rw [endExact]; exact finalZero l z lo hi
  · intro z h; rw [endExact]
    exact (finalChart.outsideB z h.2).trans (readParent z h.1)
  · intro z lo
    rw [endExact]
    let obs := fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w)
    have held : obs (ending.tapeB z)=obs (lastSeed.tapeB z) :=
      texActualAllMovingReturnMirrorRunMaterial hk hp hd hh hr hg D E low high slotLow lastSeed lastPaid z
    have seedTape : lastSeed.tapeB=base.tapeB := (congrArg Configuration.tapeB lastSeedExact).symm
    exact held.trans (congrArg obs ((congrFun seedTape z).trans (readParent z lo)))
  · intro z lo; rw [endExact]
    have away : z<W ∨ W+Int.ofNat (6*m)<z := Or.inr (by omega)
    have hold := finalChart.outsideB z away
    change ending.tapeB z=base.tapeB z at hold
    change texActualMovingHeaderLetterMaterial hd hr hg (ending.tapeB z)=_
    rw [hold]; exact readHeader z
  · intro z; rw [endExact]; exact (finalChart.leftB z).trans (readLeft z)
  · intro z; rw [endExact]
    have hold := finalChart.tapeA
    change ending.tapeA=base.tapeA at hold
    change consumedPackedKeepB h0 (nav (ending.tapeA z))=_
    rw [hold]; exact readPermanent z
  · intro z away; rw [endExact]
    have hold := finalChart.tapeA
    change ending.tapeA=base.tapeA at hold
    change ending.tapeA z=_
    rw [hold]; exact readOff z away
  · intro i hi; rw [endExact]
    have hold := finalChart.tapeA
    change ending.tapeA=base.tapeA at hold
    change (let w:=ending.tapeA (Aj+Int.ofNat i);
      slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (nav w)=false ∧ low w=decide (i=0) ∧ high w=decide (i+1=m))
    rw [hold]; exact readFlags i hi

end TwoTapes.Physical.Preparation
