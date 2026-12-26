module
public import WindowTexOriginalWindowCopybackActualLaneFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured stationary output preserves its old field at every
actual write prefix, even where the newly returned record differs. -/
theorem texOriginalSelectedStationaryWritePreservesActualOldBody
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
    let old := fun w : Fin (TexOriginalSharedFrameB p b) =>
      stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))
    ∀ t≤n,∀ z,old ((run T c t).tapeB z)=old (c.tapeB z) := by
  intro T old t ht z
  classical
  obtain ⟨_,_,_,_,_,_,written,outside⟩ := texOriginalSharedRetainedWriteMeasured hp hd hh hr E lane
    .right (by decide) n pos c start source ownsA ownsB writesB leaseA leaseB t ht
  by_cases h : ∃ i<t,z=signedRulerAddress c.headB .right i
  · obtain ⟨i,hi,rfl⟩ := h
    let y := c.tapeB (signedRulerAddress c.headB .right i)
    let raw := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y))
    let w := E (stationaryTaggedSlotData hp (c.tapeA (c.headA+Int.ofNat i))) lane
    let dst := texOriginalWriteRetainedTrack E lane w (stationaryTaggedSlotData hp raw)
    have word : (run T c t).tapeB (signedRulerAddress c.headB .right i)=
        texOriginalSharedRecordPut hp hd hh hr y dst (stationaryTaggedSlotLast raw) :=
      written i hi
    unfold old
    rw [word,(texOriginalSharedRecordPutFields hp hd hh hr y dst (stationaryTaggedSlotLast raw)).1]
    exact (stationaryTaggedSlotPutFields hp raw dst (stationaryTaggedSlotLast raw)).1
  · rw [outside z (fun i hi hz=>h ⟨i,hi,hz⟩)]

end TwoTapes.Physical.Preparation
