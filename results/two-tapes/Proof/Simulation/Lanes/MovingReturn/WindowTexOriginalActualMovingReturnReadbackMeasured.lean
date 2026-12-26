module
public import WindowTexOriginalActualMovingRepaintAndCap
public import WindowTexOriginalActualMovingHeaderThenReadback
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualMovingReturnReadbackFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual joined readback clock and physical reached tail, with real record write lease at each paid head. -/
theorem texActualMovingReturnReadbackClockMaterial {K p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Bc B0 : Int) (e m : Nat) (mp : 0<m) (room : 8≤K)
    (atBc : c.headB=Bc) (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i))
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (recordLease : ∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i))
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let _short:=texActualDetectorFixedShortRead hp ha hA
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let repaint:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let cap:=texOriginalActualMovingFreshCapTable loB hiB slotLow
    let first:=phaseSpliceTable repaint cap (phaseSpliceNewMode (3+(K+11)) (2:Fin 3)) (0:Fin 16)
    let tail:=texActualMovingReadbackAfterHeaderTableMaterial (a:=a) hp hd hh hr hg D
    let T:=texOriginalActualMovingReturnReadbackTable (K:=K) h0 hN hw ha hA hp hd hh hr hg D loB hiB
    let prefixPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2+(2+(4*m+2)+(4*m+1+2))
    let paid:=prefixPaid+(max e 1+(4*m+1))
    let R:=run T (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c))))
    let y:=R paid
    let stop:=phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2))
    let seedFirst:=phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c))
    let oldStop:=run first seedFirst prefixPaid
    let x:=phaseSpliceView (0:Fin 3) oldStop
    let tailStop:=run tail (phaseSpliceOldCfg 2 x) (max e 1+(4*m+1))
    (∀ t<paid,(R t).state≠stop) ∧ y.state=stop ∧
    y=phaseSpliceNewCfg ((3+(K+11)+3)+16) tailStop ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ prefixPaid≤(2*K+23)*m ∧
    (∀ i<4*m+1,writesB (R (prefixPaid+max e 1+i)).headB) := by
  intro nav short slotLow repaint cap first tail T prefixPaid paid R y stop seedFirst oldStop x tailStop
  obtain ⟨oldEarly,oldState,oldA,oldB,oldTape,oldFlags,oldCap,oldPermanent,oldOff,oldVisits,oldBound⟩ :=
    texOriginalActualMovingRepaintAndCap (K:=K) h0 hN hw ha hA hp loB hiB c entry Bc B0 m mp room atBc alignment
      ruler ownsA ownsB writesA leaseA leaseB cross
  have firstMeasured : TexOriginalMeasuredWriteBank first seedFirst prefixPaid oldStop ownsA ownsB := by
    refine ⟨?_,rfl,oldVisits⟩
    rw [show oldStop.state=phaseSpliceNewMode (3+(K+11)+3) (phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3))) from oldState]
    exact oldEarly
  have xA : x.headA=c.headA := oldA
  have xB : x.headB=Bc := oldB
  have xTape : x.tapeB=c.tapeB := oldTape
  have capNow (i : Nat) (hi : i≤4*m) : stationarySlotPayload (by decide : 0<2) (x.tapeA (x.headA+Int.ofNat i))=
      if i=4*m then (1:Fin 2) else 0 := by
    rw [xA]
    have bit := oldCap i hi
    unfold texEpochSlotOneWindowCap at bit
    change decide (stationarySlotPayload (by decide : 0<2) (x.tapeA (c.headA+Int.ofNat i))=(1:Fin 2))=_ at bit
    by_cases here:i=4*m
    · rw [ite_eq_left here]
      rw [decide_eq_true_eq.mpr here] at bit
      exact decide_eq_true_eq.mp bit
    · rw [ite_eq_right here]
      rw [decide_eq_false_iff_not.mpr here] at bit
      apply Fin.ext
      have neq : (stationarySlotPayload (by decide : 0<2) (x.tapeA (c.headA+Int.ofNat i))).val≠1 :=
        fun eq=>(decide_eq_false_iff_not.mp bit) (Fin.ext eq)
      have lim := (stationarySlotPayload (by decide : 0<2) (x.tapeA (c.headA+Int.ofNat i))).isLt
      omega
  have widthPos : 4*m<K*m := by
    have le:8*m≤K*m := Nat.mul_le_mul_right m room
    omega
  have nowLease (i : Nat) (hi : i≤4*m) : ownsA (x.headA+Int.ofNat i) ∧ writesA (x.headA+Int.ofNat i) := by rw [xA]; exact leaseA i (by omega)
  have park : ownsA x.headA := by simpa using (nowLease 0 (Nat.zero_le _)).1
  have nowHeader : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=x.tapeB (Bc+Int.ofNat i); H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (x.tapeB Bc)=false) := by rw [xTape]; exact header
  obtain ⟨tailEarly,tailState,tailA,tailB,tailData,tailKeep,tailOff,tailParent,tailGuides,tailLeft,tailHeader,tailVisits,tailGrant⟩ :=
    texOriginalActualMovingHeaderThenReadback hp hd hh hr hg D E x rfl Bc e m xB nowHeader capNow
      ownsA ownsB writesA writesB park headerLease headerGrant nowLease recordLease recordGrant
  have tailMeasured : TexOriginalMeasuredWriteBank tail (phaseSpliceView (0:Fin 5) oldStop) (max e 1+(4*m+1))
      tailStop ownsA ownsB := by
    refine ⟨?_,rfl,tailVisits⟩
    rw [show tailStop.state=phaseSpliceNewMode 3 (1:Fin 2) from tailState]
    exact tailEarly
  have joined:=texOriginalMeasuredWriteBankAppend first tail seedFirst oldStop (0:Fin 5) tailStop prefixPaid (max e 1+(4*m+1))
    (by omega) ownsA ownsB firstMeasured tailMeasured
  rw [show oldStop.state=phaseSpliceNewMode (3+(K+11)+3) (phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3))) from oldState] at joined
  have reached : y=phaseSpliceNewCfg ((3+(K+11)+3)+16) tailStop := joined.atStop
  have terminal : (phaseSpliceNewCfg ((3+(K+11)+3)+16) tailStop).state=stop :=
    congrArg (phaseSpliceNewMode ((3+(K+11)+3)+16)) tailState
  have early := joined.first
  rw [terminal] at early
  refine ⟨early,(congrArg Configuration.state reached).trans terminal,reached,joined.visits,oldBound,?_⟩
  intro i hi
  have hit:(run first seedFirst prefixPaid).state=
      phaseSpliceNewMode (3+(K+11)+3) (phaseSpliceNewMode 11 (phaseSpliceNewMode 2 (2:Fin 3))) := oldState
  obtain ⟨_,post⟩:=runPhaseSpliceAtFirst first tail _ (0:Fin 5) seedFirst prefixPaid hit oldEarly
  have pos:0<max e 1+i := by omega
  have exactClock:prefixPaid+max e 1+i=prefixPaid+(max e 1+i-1+1) := by omega
  have replay:=post (max e 1+i-1)
  change R (prefixPaid+(max e 1+i-1+1))=
    phaseSpliceNewCfg ((3+(K+11)+3)+16) (run tail (phaseSpliceView (0:Fin 5) oldStop) (max e 1+i-1+1)) at replay
  rw [exactClock,replay,show max e 1+i-1+1=max e 1+i by omega]
  exact tailGrant i hi

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original complete physical moving return readback, exact clock and exact attained fields. -/
theorem texOriginalActualMovingReturnReadbackMeasured {K p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Bc B0 : Int) (e m : Nat) (mp : 0<m) (room : 8≤K)
    (atBc : c.headB=Bc) (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (ownsA ownsB writesA writesB : Int → Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i))
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (recordLease : ∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i))
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i)) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let repaint:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let cap:=texOriginalActualMovingFreshCapTable loB hiB slotLow
    let _first:=phaseSpliceTable repaint cap (phaseSpliceNewMode (3+(K+11)) (2:Fin 3)) (0:Fin 16)
    let _tail:=texActualMovingReadbackAfterHeaderTableMaterial (a:=a) hp hd hh hr hg D
    let T:=texOriginalActualMovingReturnReadbackTable (K:=K) h0 hN hw ha hA hp hd hh hr hg D loB hiB
    let prefixPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2+(2+(4*m+2)+(4*m+1+2))
    let paid:=prefixPaid+(max e 1+(4*m+1))
    let R:=run T (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c))))
    let y:=R paid
    let stop:=phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2))
    (∀ t<paid,(R t).state≠stop) ∧ y.state=stop ∧
    y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=Bc+Int.ofNat e+Int.ofNat (4*m) ∧
    (∀ i≤4*m,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j) ∧
    (∀ i<K*m,let w:=y.tapeA (c.headA+Int.ofNat i);
      slotLow w=decide (i=0) ∧ rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin h0 (nav w)=false ∧
      rulerLowBit (short w)=decide (i=0) ∧ rulerHighBit (short w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,consumedPackedKeepB h0 (nav (y.tapeA z))=consumedPackedKeepB h0 (nav (c.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,z<Bc → y.tapeB z=c.tapeB z) ∧
    (∀ z,Bc≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m) → ∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=false) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,texActualMovingHeaderLetterMaterial hd hr hg (y.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (c.tapeB z)) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ prefixPaid≤(2*K+23)*m ∧
    (∀ i<4*m+1,writesB (R (prefixPaid+max e 1+i)).headB) := by
  intro nav short slotLow repaint cap first tail T prefixPaid paid R y stop
  obtain ⟨early,hit,reached,visits,cost,grant⟩:= texActualMovingReturnReadbackClockMaterial
    (K:=K) h0 hN hw ha hA hp hd hh hr hg D E loB hiB c entry Bc B0 e m mp room atBc alignment ruler header
    ownsA ownsB writesA writesB leaseA leaseB cross headerLease headerGrant recordLease recordGrant
  obtain ⟨atA,atB,data,flags,capNow,keep,off,parent,guides,left,letters⟩:= texActualMovingReturnReadbackFieldsMaterial
    (K:=K) h0 hN hw ha hA hp hd hh hr hg D E loB hiB c entry Bc B0 e m mp room atBc alignment ruler header
    ownsA ownsB writesA writesB leaseA leaseB cross headerLease headerGrant recordLease recordGrant reached
  exact ⟨early,hit,atA,atB,data,flags,capNow,keep,off,parent,guides,left,letters,visits,cost,grant⟩

end TwoTapes.Physical.Preparation
