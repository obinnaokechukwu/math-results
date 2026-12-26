module
public import WindowTexOriginalSharedRetainedWriteMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texSharedWindowLaneWord {p b k g : Nat} (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (y : Fin (TexOriginalSharedFrameB p b))
    (j : Fin k) : Fin g × Bool :=
  E (stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y)))) j

/-- Exact selected-lane update on the fixed W carrier after actual
n paid copy rows at that lane's own physical radius-left. Even
when a different lane's radius overlaps, its data and mark are held. -/
theorem texOriginalWindowCopybackActualLaneFields
    {p b h k g : Nat} (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (n : Nat) (pos : 0<n)
    (c : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b)) (start : c.state=0)
    (source : ∀ i<n,stationaryTaggedSlotLast (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (signedRulerAddress c.headB .right i) ∧ writesB (signedRulerAddress c.headB .right i)) :
    let T := texOriginalSharedRetainedWriteTable hp hd hh hr E lane .right
    let y := run T c n
    let B := signedRulerAddress c.headB .right
    let field := texSharedWindowLaneWord hp hd hh hr E
    (∀ i<n,field (y.tapeB (B i)) lane=E (stationaryTaggedSlotData hp (c.tapeA (c.headA+Int.ofNat i))) lane) ∧
    (∀ j : Fin k,j≠lane → ∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ z,(∀ i<n,z≠B i) → y.tapeB z=c.tapeB z) := by
  intro T y B field
  obtain ⟨_,_,_,_,_,_,copied,outside⟩ := texOriginalSharedRetainedWriteMeasured hp hd hh hr E lane
    .right (by decide) n pos c start source ownsA ownsB writesB leaseA leaseB n (Nat.le_refl _)
  have selected (i : Nat) (hi : i<n) (j : Fin k) :
      field (y.tapeB (B i)) j=
        if j=lane then E (stationaryTaggedSlotData hp (c.tapeA (c.headA+Int.ofNat i))) lane
        else field (c.tapeB (B i)) j := by
    let x := c.tapeA (c.headA+Int.ofNat i)
    let w := c.tapeB (B i)
    let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
    let dst := texOriginalWriteRetainedTrack E lane (E (stationaryTaggedSlotData hp x) lane)
      (stationaryTaggedSlotData hp body)
    have write : y.tapeB (B i)=texOriginalSharedRecordPut hp hd hh hr w dst (stationaryTaggedSlotLast body) :=
      copied i hi
    have lex := (texOriginalSharedRecordPutFields hp hd hh hr w dst (stationaryTaggedSlotLast body)).1
    have fields := (stationaryTaggedSlotPutFields hp body dst (stationaryTaggedSlotLast body)).2.1
    unfold field texSharedWindowLaneWord
    rw [write,lex,fields]
    exact texOriginalWriteRetainedTrackFields E lane j (E (stationaryTaggedSlotData hp x) lane)
      (stationaryTaggedSlotData hp body)
  refine ⟨?_,?_,outside⟩
  · intro i hi
    exact (selected i hi lane).trans (ite_eq_left rfl)
  · intro j ne z
    classical
    by_cases hit : ∃ i<n,z=B i
    · obtain ⟨i,hi,rfl⟩ := hit
      exact (selected i hi j).trans (ite_eq_right ne)
    · rw [outside z (fun i hi eq=>hit ⟨i,hi,eq⟩)]

end TwoTapes.Physical.Preparation
