module
public import WindowTexActualSelectedEnlargedCleanFirstIngressMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The physical block count is independent of logical lanes k.
Same literal selected first-direct stage and positive/zero
branch, measured with the actual smaller A ownership
predicate Aj..Aj+4m. Every original physical A lease is
exactly an indexed cell in this interval. Thus the actual
paid run cannot write any other A cell. This is the same
fixed trace and measured clock, not a new run assumption. -/
theorem texActualSelectedEnlargedCleanFirstIngressNarrowAExteriorMaterial {p a b k g gamma : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g) (kp : 0<k)
    (D : (Fin (k+1)→Bool)≃Fin g) (E : Fin p≃TexOriginalLogicalRecord k gamma)
    (blocks : Nat)
    (c : Configuration 2 (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (entry : c.state=0)
    (Aj Bp Bc B0 : Int) (m s L K u : Nat)
    (mp : 0<m) (sp : 0<s) (room : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=Bp)
    (layout : Bc=Bp+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m))
    (mirrorChart : ∀ z,Bp≤z → z≤Bc-2 →
      texEpochMirrorHighMarker D hg (c.tapeB z)=decide (z=Bc-2))
    (arithHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc-2)))))=true)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (shortBChart : ∀ i<m,let w:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m))
    (center : Fin k→Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (guide : ∀ z,Bp≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (c.tapeB z)=
        if z=Bp ∨ z=Bc-1 then 1 else 0)
    (bSpan : Bp≤Bc-2)
    (header : ∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i))))=decide (i+1=s))
    (shortAChart : ∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp w))=decide (i+1=m))
    (tileChart : ∀ j<2^u,∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (c.tapeA (Aj+Int.ofNat (j*(K*m)+t)))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (t=0))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (e : Nat) (mScale : m=2^e) (eScale : e=texShortExponent s)
    (corrected : ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))
    (ownsB writeA writeB : Int→Prop)
    (slot : ∀ i≤4*m,writeA (Aj+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (parentRight : ownsB (Bc-1) ∧ writeB (Bc-1))
    (childHeader : ∀ i≤e,ownsB (Bc+Int.ofNat i) ∧ writeB (Bc+Int.ofNat i))
    (childRecord : ∀ i≤4*m,ownsB ((Bc+Int.ofNat e)+Int.ofNat i) ∧ writeB ((Bc+Int.ofNat e)+Int.ofNat i))
    (childBack : ∀ i≤e,ownsB ((Bc+Int.ofNat e)-Int.ofNat i)) :
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E
    let stageSeed:=phaseSpliceOldCfg (15+(11*k+1)) c
    let len:=((Bc-2)-Bp).toNat+1
    let cut:=(1+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=len+(cut+(List.ofFn bill).sum)
    let aTime:=((Bc-1)-(Bp+Int.ofNat s)).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let localPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let T:=texActualR6FirstDirectFixedIngressTableMaterial C
    let seed:=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed))
    let total:=stagePaid+1+localPaid
    let R:=run T seed
    (∀ t≤total,Aj≤(R t).headA ∧ (R t).headA≤Aj+Int.ofNat (4*m)) ∧
    ∀ t≤total,∀ z,z<Aj ∨ Aj+Int.ofNat (4*m)<z → (R t).tapeA z=c.tapeA z := by
  intro C stageSeed len cut n bill stagePaid aTime pTime localPaid T seed total R
  let narrow (z : Int):=Aj≤z ∧ z≤Aj+Int.ofNat (4*m)
  have narrowSlot (i : Nat) (hi : i≤4*m) : narrow (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i) := by
    refine ⟨?_,slot i hi⟩
    unfold narrow
    simp only [Int.ofNat_eq_natCast]
    omega
  have measured:=texActualSelectedEnlargedCleanFirstIngressMeasuredMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E blocks
    c entry Aj Bp Bc B0 m s L K u mp sp room atA atB layout mirrorChart arithHigh shortHigh shortBChart center left right
    guide bSpan header shortAChart tileChart marked e mScale eScale corrected narrow ownsB writeA writeB
    narrowSlot shortLease homeLease readLease bLease parentRight childHeader childRecord childBack
  have outcome : TexActualFirstIngressMeasuredOutcomeMaterial hp hA hd hr hg C stageSeed stagePaid localPaid e m Bc narrow ownsB :=
    measured.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,allVisits⟩:=outcome
  have actual (t : Nat) (ht : t≤total) : Aj≤(R t).headA ∧ (R t).headA≤Aj+Int.ofNat (4*m) :=
    (allVisits t ht).1
  refine ⟨actual,?_⟩
  intro t
  induction t with
  | zero =>
    intro _ z _
    rfl
  | succ t ih =>
    intro ht z outside
    have prev : t≤total := by omega
    let x:=R t
    have visited : Aj≤x.headA ∧ x.headA≤Aj+Int.ofNat (4*m) := actual t prev
    have away : z≠x.headA := by omega
    change overwrite x.tapeA x.headA (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA z=c.tapeA z
    rw [overwrite,ite_eq_right away]
    exact ih prev z outside

end TwoTapes.Physical.Preparation
