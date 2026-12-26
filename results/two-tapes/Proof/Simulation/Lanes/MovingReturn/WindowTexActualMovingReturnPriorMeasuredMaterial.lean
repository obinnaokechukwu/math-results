module
public import WindowTexOriginalActualMovingReturnReadbackMeasured
public import WindowTexOriginalActualMovingReturnInitialReanchor
public import WindowTexOriginalActualMovingFullReturnTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual full returned record readback followed by actual reanchor.
This exposes precisely the attained physical entrance for the
all-lane returned W writer, not a hypothetical future W chart. -/
theorem texActualMovingReturnPriorMeasuredMaterial {K p a b k g r : Nat} (hk : 0<k)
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
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (_headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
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
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    let low:=fun w=>rulerLowBit (short w)
    let high:=fun w=>rulerHighBit (short w)
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let readback:=texOriginalActualMovingReturnReadbackTable (K:=K) h0 hN hw ha hA hp hd hh hr hg D loB hiB
    let reanchor:=texOriginalActualMovingReturnInitialReanchorTable D hg ⟨0,hk⟩ slotLow
    let q:=texOriginalMovingReturnUniformCount k
    let prefixPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2+(2+(4*m+2)+(4*m+1+2))
    let readPaid:=prefixPaid+(max e 1+(4*m+1))
    let limit:=Bc+Int.ofNat e+Int.ofNat (4*m)
    let firstLane : Fin k:=⟨0,hk⟩
    let cue:=W+Int.ofNat (if sign firstLane then head firstLane+2*m else head firstLane-2*m)
    let reacPaid:=(limit-cue).toNat+1+(4*m+1+((W+Int.ofNat (6*m)-cue).toNat+1))
    let seedRead:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)))
    let readStop:=run readback seedRead readPaid
    let reStop : Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
      ⟨phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)),readStop.tapeA,readStop.tapeB,Aj,W+Int.ofNat (6*m)⟩
    let prior:=phaseSpliceTable readback reanchor (phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2))) (0:Fin 6)
    let priorStop:=phaseSpliceNewCfg (texOriginalActualMovingReturnReadbackCount K) reStop
    let base : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) := phaseSpliceView ⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩ priorStop
    TexOriginalMeasuredWriteBank prior (phaseSpliceOldCfg 6 seedRead) (readPaid+reacPaid) priorStop ownsA ownsB ∧
    (∀ l i,i≤6*m → texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l))) ∧
    (∀ l z,W≤z → z≤limit → texEpochLaneGuideRead D hg (base.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m))) ∧
    (∀ l,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) ∧
    (∀ l : Fin k,W+Int.ofNat (8*m+1+l.val)≤limit) ∧
    (∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m)) ∧
    (∀ i≤4*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (base.tapeA (Aj+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ l i,i≤4*m → texEpochIncomingSlotDatum hp E (base.tapeA (Aj+Int.ofNat i)) l=
      (out.data l (v.head l+Int.ofNat i-Int.ofNat (2*m)),decide (v.head l+Int.ofNat i-Int.ofNat (2*m)=out.head l))) ∧
    (∀ z,z<Bc → base.tapeB z=c.tapeB z) ∧
    (∀ z,texActualMovingHeaderLetterMaterial hd hr hg (base.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (c.tapeB z)) ∧
    (∀ z,texEpochRecordLeftRead hg (base.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,consumedPackedKeepB h0 (nav (base.tapeA z))=consumedPackedKeepB h0 (nav (c.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠Aj+Int.ofNat i) → base.tapeA z=c.tapeA z) ∧
    (∀ i<K*m,let w:=base.tapeA (Aj+Int.ofNat i);
      slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (nav w)=false ∧ low w=decide (i=0) ∧ high w=decide (i+1=m)) ∧
    readPaid+reacPaid≤(2*K+n+45)*m+4 := by
  intro nav short low high slotLow readback reanchor q prefixPaid readPaid limit firstLane cue reacPaid seedRead readStop reStop prior priorStop base
  have widthPos : 4*m<K*m := by have le:8*m≤K*m:=Nat.mul_le_mul_right m room; omega
  have wBefore : W+Int.ofNat (6*m)<Bc := by
    rw [layout]
    have le : 12*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have bound : 6*m<(n+2)*m := by omega
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) W
  have WbeforeBc : W<Bc := by have nn : 0≤Int.ofNat (6*m):=Int.natCast_nonneg _; omega
  have signBefore (l : Fin k) : W+Int.ofNat (8*m+1+l.val)<Bc := by
    rw [layout]
    have le : (k+12)*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have lm := l.isLt
    have km : k≤k*m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (Nat.succ_le_of_lt mp)
    have eq : (k+12)*m=k*m+12*m := Nat.add_mul _ _ _
    rw [eq] at le
    have bound : 8*m+1+l.val<(n+2)*m := by omega
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr bound) W
  have cueBound (l : Fin k) : W≤W+Int.ofNat (if sign l then head l+2*m else head l-2*m) ∧
      W+Int.ofNat (if sign l then head l+2*m else head l-2*m)<Bc := by
    have h:=within l
    have idx : (if sign l then head l+2*m else head l-2*m)≤6*m := by cases sign l <;> simp <;> omega
    have nn : 0≤Int.ofNat (if sign l then head l+2*m else head l-2*m) := Int.natCast_nonneg _
    have upper : Int.ofNat (if sign l then head l+2*m else head l-2*m)≤Int.ofNat (6*m) := Int.ofNat_le.mpr idx
    omega
  obtain ⟨readEarly,readState,readA,readB,readData,readFlags,readCap,readPermanent,readOff,readParent,readGuides,readLeft,readHeader,readVisits,readBound,_readGrant⟩ :=
    texOriginalActualMovingReturnReadbackMeasured (K:=K) h0 hN hw ha hA hp hd hh hr hg D E loB hiB c entry Bc B0 e m mp room
      atBc alignment ruler header ownsA ownsB writesA writesB (fun i hi=>by rw [atA]; exact leaseA i hi) leaseB cross
      headerLease headerGrant (fun i hi=>corridor _ (by have nn : 0≤Int.ofNat e:=Int.natCast_nonneg _; have ii : 0≤Int.ofNat i:=Int.natCast_nonneg _; omega) (by have h: Int.ofNat i≤Int.ofNat (4*m):=Int.ofNat_le.mpr hi; omega)) recordGrant
  have readMeasured : TexOriginalMeasuredWriteBank readback seedRead readPaid readStop ownsA ownsB := by
    refine ⟨?_,rfl,readVisits⟩
    rw [show readStop.state=phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2)) from readState]
    exact readEarly
  have allCues (l : Fin k) (z : Int) (lo : W≤z) (hi : z≤limit) :
      texEpochLaneGuideRead D hg (readStop.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m)) := by
    by_cases earlier:z<Bc
    · have held : readStop.tapeB z=c.tapeB z := readParent z earlier
      rw [held]
      exact parentCues l z lo earlier
    · have clear : texEpochLaneGuideRead D hg (readStop.tapeB z) l.castSucc=false := readGuides z (by omega) hi l.castSucc
      rw [clear]
      have ne : z≠W+Int.ofNat (if sign l then head l+2*m else head l-2*m) := by
        have h:=(cueBound l).2; omega
      exact (decide_eq_false_iff_not.mpr ne).symm
  let x:=phaseSpliceView (0:Fin 2) readStop
  have xA : x.headA=Aj+Int.ofNat (4*m) := readA.trans (congrArg (fun z=>z+Int.ofNat (4*m)) atA)
  have xB : x.headB=limit := readB
  have xBadd : x.headB=Bc+Int.ofNat (e+4*m) := xB.trans (by
    change Bc+Int.ofNat e+Int.ofNat (4*m)=Bc+Int.ofNat (e+4*m)
    exact (Int.add_assoc Bc (Int.ofNat e) (Int.ofNat (4*m))).trans
      (congrArg (fun z : Int=>Bc+z) (Int.ofNat_add_ofNat e (4*m)).symm))
  have slot (i : Nat) (hi : i≤4*m) : slotLow (x.tapeA (Aj+Int.ofNat i))=decide (i=0) := by
    rw [←atA]; exact (readFlags i (by omega)).1
  have wallNow (i : Nat) (hi : i≤6*m) : texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    change texEpochLaneGuideRead D hg (readStop.tapeB (W+Int.ofNat i)) (Fin.last k)=_
    have held : readStop.tapeB (W+Int.ofNat i)=c.tapeB (W+Int.ofNat i) := readParent _ (by have h : Int.ofNat i≤Int.ofNat (6*m):=Int.ofNat_le.mpr hi; omega)
    rw [held]; exact wall i hi
  have cueNow (z : Int) (lo : cue≤z) (hi : z≤x.headB) :
      texEpochLaneGuideRead D hg (x.tapeB z) firstLane.castSucc=decide (z=cue) :=
    allCues firstLane z (le_trans (cueBound firstLane).1 lo) (by rwa [xB] at hi)
  have reRun:=texOriginalActualMovingReturnInitialReanchor D hg firstLane slotLow x rfl Aj W Bc m e n (head firstLane)
    mp ep (sign firstLane) (within firstLane) xA layout xBadd (by omega) cueNow wallNow slot ownsA ownsB
    (fun i hi=>(leaseA i (by omega)).1) (fun z lo hi=>corridor z lo (by rwa [xB] at hi))
  obtain ⟨reMeasured0,reBound⟩:=reRun
  rw [xB] at reMeasured0 reBound
  have reMeasured : TexOriginalMeasuredWriteBank reanchor (phaseSpliceView (0:Fin 6) readStop) reacPaid reStop ownsA ownsB :=
    ⟨reMeasured0.1,reMeasured0.2.1,reMeasured0.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend readback reanchor seedRead readStop (0:Fin 6) reStop readPaid reacPaid
    (by dsimp [reacPaid]; omega) ownsA ownsB readMeasured reMeasured
  rw [show readStop.state=phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2)) from readState] at joined
  have oldNow (l : Fin k) (i : Nat) (hi : i≤6*m) :
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (base.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l)) := by
    change texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (readStop.tapeB _)) l=_
    have held : readStop.tapeB (W+Int.ofNat i)=c.tapeB (W+Int.ofNat i) := readParent _ (by have h : Int.ofNat i≤Int.ofNat (6*m):=Int.ofNat_le.mpr hi; omega)
    rw [held]
    exact oldW l i hi
  have signsNow (l : Fin k) : texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l := by
    change texEpochLaneGuideRead D hg (readStop.tapeB _) (Fin.last k)=_
    have held : readStop.tapeB (W+Int.ofNat (8*m+1+l.val))=c.tapeB (W+Int.ofNat (8*m+1+l.val)) := readParent _ (signBefore l)
    rw [held]
    exact signChart l
  have shortNow (i : Nat) (hi : i<m) : let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m) := by
    change low (readStop.tapeA (Aj+Int.ofNat i))=_ ∧ high (readStop.tapeA (Aj+Int.ofNat i))=_
    rw [←atA]
    have f:=readFlags i (by omega)
    exact ⟨f.2.2.2.1,f.2.2.2.2⟩
  have stage (l : Fin k) (i : Nat) (hi : i≤4*m) :
      texEpochIncomingSlotDatum hp E (base.tapeA (Aj+Int.ofNat i)) l=
      (out.data l (v.head l+Int.ofNat i-Int.ofNat (2*m)),decide (v.head l+Int.ofNat i-Int.ofNat (2*m)=out.head l)) := by
    change texEpochIncomingSlotDatum hp E (readStop.tapeA (Aj+Int.ofNat i)) l=_
    rw [←atA]
    exact (readData i hi l).trans (childColumns i hi l)
  have limitChart (l : Fin k) : W+Int.ofNat (8*m+1+l.val)≤limit := by
    have h:=signBefore l
    have en : 0≤Int.ofNat e:=Int.natCast_nonneg _
    have mn : 0≤Int.ofNat (4*m):=Int.natCast_nonneg _
    change W+Int.ofNat (8*m+1+l.val)≤Bc+Int.ofNat e+Int.ofNat (4*m)
    exact le_trans (le_of_lt h) (le_trans (Int.le_add_of_nonneg_right en) (Int.le_add_of_nonneg_right mn))
  refine ⟨joined,oldNow,allCues,signsNow,limitChart,shortNow,slot,?_,wallNow,stage,readParent,readHeader,readLeft,readPermanent,?_,?_,?_⟩
  · intro i hi
    change texEpochSlotOneWindowCap (readStop.tapeA (Aj+Int.ofNat i))=_
    rw [←atA]; exact readCap i hi
  · intro z away
    exact readOff z (fun i hi=>by rw [atA]; exact away i hi)
  · intro i hi
    change (let w:=readStop.tapeA (Aj+Int.ofNat i);
      slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (nav w)=false ∧ low w=decide (i=0) ∧ high w=decide (i+1=m))
    rw [←atA]; exact readFlags i hi
  · have rr : readPaid≤(2*K+28)*m+1 := by
      have maxBound : max e 1≤m := max_le ep (Nat.succ_le_of_lt mp)
      have sum : (2*K+28)*m=(2*K+23)*m+5*m := by rw [show 2*K+28=2*K+23+5 by omega,Nat.add_mul]
      rw [sum]
      dsimp [readPaid]
      omega
    have rBound : reacPaid≤(n+17)*m+3 := by
      change (limit-cue).toNat+1+(4*m+1+((W+Int.ofNat (6*m)-cue).toNat+1))≤_
      exact reBound
    have sum : (2*K+n+45)*m=(2*K+28)*m+(n+17)*m := by rw [show 2*K+n+45=2*K+28+(n+17) by omega,Nat.add_mul]
    rw [sum]
    omega

end TwoTapes.Physical.Preparation
