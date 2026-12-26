module
public import WindowTexOriginalActualAllSuccessfulShiftTable
public import WindowTexOriginalActualSuccessfulShiftLaneMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualSuccessfulShiftLanePaid (W Bc : Int) (m used : Nat) : Nat :=
  ((6*m+1)+m+1+(((Bc-1)-(W+Int.ofNat used)).toNat+1+1+1))+
  (6*(m+m)+1+(7*m+1+m+1)+1+(((Bc-2)-(W+Int.ofNat used)).toNat+1+1))+
  (((6*m-used+1)+(m+2)+used)+((1+6*m+1)+((W+Int.ofNat (7*m+1)+Int.ofNat (used-1)-(W+Int.ofNat (6*m))).toNat+1+(6*m+1))+(6*m+1)+(7*m+1)))

/-- Exact causal chart during the fixed selected shift fold.
Only earlier actual lanes are shifted; unprocessed lanes
remain at their old logical window and recovered saved A prefix.
The parent-owned raw controls and true exterior are held. -/
structure TexOriginalActualShiftPrefixChart {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W : Int) (m : Nat) (used : Fin k→Nat)
    (base : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (done : Nat) (x : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) : Prop where
  mode : x.state=0
  atA : x.headA=Aj
  atB : x.headB=W+Int.ofNat (6*m)
  rawA : ∀ z,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (x.tapeA z))=
    texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (base.tapeA z))
  rawB : ∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z))
  exteriorB : ∀ z,z<W∨W+Int.ofNat (6*m)<z→x.tapeB z=base.tapeB z
  leftB : ∀ z,texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (base.tapeB z)
  wallB : ∀ z,texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)
  pendingA : ∀ j : Fin k,done≤j.val→∀ z,texEpochIncomingSlotDatum hp E (x.tapeA z) j=texEpochIncomingSlotDatum hp E (base.tapeA z) j
  pendingB : ∀ j : Fin k,done≤j.val→∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z)) j=
    texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z)) j
  emitted : ∀ j : Fin k,j.val<done→∀ i<used j,texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) j=
    ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat i))) j).1,true)
  valid : ∀ j : Fin k,j.val<done→∀ i<m,(texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) j).2=decide (i<used j)
  shifted : ∀ j : Fin k,j.val<done→∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB (W+Int.ofNat i))) j=
    if i≤6*m-used j then texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB (W+Int.ofNat (used j+i)))) j
    else ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat (i-(6*m-used j+1))))) j).1,false)
  zero : ∀ j : Fin k,j.val<done→∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochLaneGuideRead D hg (x.tapeB z) j.castSucc=false

theorem texOriginalActualShiftPrefixInitial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (Aj W : Int) (m : Nat) (used : Fin k→Nat)
    (base : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (mode : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m)) :
    TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base 0 base :=
  ⟨mode,atA,atB,fun _=>rfl,fun _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl,
    fun _ _ _=>rfl,fun _ _ _=>rfl,fun _j h=>False.elim (Nat.not_lt_zero _ h),
    fun _j h=>False.elim (Nat.not_lt_zero _ h),fun _j h=>False.elim (Nat.not_lt_zero _ h),
    fun _j h=>False.elim (Nat.not_lt_zero _ h)⟩

end TwoTapes.Physical.Preparation
