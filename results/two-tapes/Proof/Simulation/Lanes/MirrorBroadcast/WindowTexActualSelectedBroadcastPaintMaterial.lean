module
public import WindowTexActualSelectedBroadcastSafeStampMaterial
public import WindowTexActualBroadcastWritePassMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected reflected paint bank: the B high is
the first A low, B low the final A high, and the actual
reflected selected prefix is the new validity digit. -/
def texActualSelectedBroadcastPaintTableMaterial {a p k g b : Nat}
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (prefB highB lowB : Fin b→Bool) : Table 2 (TexActualSuccessShiftA p a) b :=
  texActualBroadcastWritePassTableMaterial
    (fun x y=>texActualSelectedBroadcastSafeStampMaterial hw ha hA hp E lane x (prefB y) (highB y) (lowB y) false) lowB

/-- Genuine selected mirror broadcast across one short
prefix, exact m paid, actual nav and older markers and
other lanes held on every paid prefix. New selected data
validity and short cap and cleared ordinary sentinel are
observed at their actual written A cells. -/
theorem texActualSelectedBroadcastPaintMeasuredMaterial {a p k g b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (prefB highB lowB : Fin b→Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (m used : Nat) (mp : 0<m) (entry : c.state=0)
    (mirror : ∀ i<m,let w:=c.tapeB (signedRulerAddress c.headB .left i)
      prefB w=decide (i<used) ∧ highB w=decide (i=0) ∧ lowB w=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i)∧writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texActualSelectedBroadcastPaintTableMaterial hw ha hA hp E lane prefB highB lowB
    let R:=run T c
    let y:=R m
    let datum:=texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    (∀ t<m,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (m-1) ∧ y.headB=signedRulerAddress c.headB .left (m-1) ∧
    y.tapeB=c.tapeB ∧ (∀ t≤m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i)
      datum w lane=((datum (c.tapeA (c.headA+Int.ofNat i)) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ t≤m,∀ z,nav ((R t).tapeA z)=nav (c.tapeA z) ∧
      texActualSelectedBroadcastOlderBitsMaterial ((R t).tapeA z)=texActualSelectedBroadcastOlderBitsMaterial (c.tapeA z)) ∧
    (∀ t≤m,∀ j≠lane,∀ z,datum ((R t).tapeA z) j=datum (c.tapeA z) j) ∧
    (∀ t≤m,∀ z,(∀ i<m,z≠c.headA+Int.ofNat i)→(R t).tapeA z=c.tapeA z) := by
  intro T R y datum nav
  let put (x : Fin (TexActualSuccessShiftA p a)) (w : Fin b):=
    texActualSelectedBroadcastSafeStampMaterial hw ha hA hp E lane x (prefB w) (highB w) (lowB w) false
  let keep (w : Fin (TexActualSuccessShiftA p a)):=
    (nav w,texActualSelectedBroadcastOlderBitsMaterial w,fun j : Fin k=>if j=lane then none else some (datum w j))
  have hold (x : Fin (TexActualSuccessShiftA p a)) (w : Fin b) : keep (put x w)=keep x := by
    obtain ⟨sameNav,_,_,older,_,other⟩:=texActualSelectedBroadcastSafeStampFieldsMaterial h0 hN hw ha hA hp E lane x
      (prefB w) (highB w) (lowB w) false
    apply Prod.ext sameNav
    apply Prod.ext older
    funext j
    by_cases same : j=lane
    · simp only [keep,ite_eq_left same]
    · simp only [keep,ite_eq_right same]
      have datumEq : datum (put x w) j=datum x j := other j same
      exact congrArg some datumEq
  have actual:=texActualBroadcastWritePassMeasuredMaterial put lowB keep hold c m mp entry
    (fun i hi=>(mirror i hi).2.2) ownsA ownsB writesA leaseA leaseB
  obtain ⟨state,atA,atB,heldB,_,_,ink,_,_⟩:=actual m le_rfl
  have state' : y.state=(if m=m then 1 else 0) := state
  rw [ite_eq_left rfl] at state'
  have finalA : y.headA=c.headA+Int.ofNat (min m (m-1)) := atA
  have finalB : y.headB=signedRulerAddress c.headB .left (min m (m-1)) := atB
  rw [Nat.min_eq_right (Nat.sub_le _ _)] at finalA finalB
  refine ⟨?_,state',finalA,finalB,heldB,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ((actual t ht.le).1.trans (ite_eq_right (Nat.ne_of_lt ht)))
  · intro t ht
    exact ⟨(actual t ht).2.2.2.2.1,(actual t ht).2.2.2.2.2.1⟩
  · intro i hi
    let x:=c.tapeA (c.headA+Int.ofNat i)
    let w:=c.tapeB (signedRulerAddress c.headB .left i)
    have painted : y.tapeA (c.headA+Int.ofNat i)=put x w := ink i hi
    rw [painted]
    obtain ⟨pbit,hbit,lbit⟩:=mirror i hi
    obtain ⟨_,short,outer,_,valid,_⟩:=texActualSelectedBroadcastSafeStampFieldsMaterial h0 hN hw ha hA hp E lane x
      (prefB w) (highB w) (lowB w) false
    have prefEq : prefB w=decide (i<used) := pbit
    have highEq : highB w=decide (i=0) := hbit
    have lowEq : lowB w=decide (i+1=m) := lbit
    exact ⟨valid.trans (congrArg (fun v=>((datum x lane).1,v)) prefEq),
      short.trans (congrArg₂ rulerTwoBits highEq lowEq),outer⟩
  · intro t ht z
    have same:= (actual t ht).2.2.2.2.2.2.2.2 z
    exact ⟨congrArg Prod.fst same,congrArg (fun v=>v.2.1) same⟩
  · intro t ht j other z
    have same:= (actual t ht).2.2.2.2.2.2.2.2 z
    have fn:=congrArg (fun v=>v.2.2) same
    have point:=congrFun fn j
    change (if j=lane then none else some (datum ((R t).tapeA z) j))=
      (if j=lane then none else some (datum (c.tapeA z) j)) at point
    rw [ite_eq_right other,ite_eq_right other] at point
    exact Option.some.inj point
  · intro t ht z away
    exact (actual t ht).2.2.2.2.2.2.2.1 z (fun i hi=>away i (hi.trans_le ht))

end TwoTapes.Physical.Preparation
