module
public import WindowTexOriginalDirectSuffixSelectedLaneStageMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalDirectSuffixActualStagedLaneFields {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k) (n : Nat) (pos : 0<n)
    (c : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b)) (start : c.state=0)
    (last : ∀ i<n,stationaryTaggedSlotLast (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalDirectSuffixSelectedLaneStageTable hp hd hh hr E lane
    let y := run T c n
    let tuple := fun z=>E (stationaryTaggedSlotData hp z)
    (∀ i<n,tuple (y.tapeA (c.headA+Int.ofNat i)) lane=
      texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane) ∧
    (∀ j : Fin k,j≠lane → ∀ z,tuple (y.tapeA z) j=tuple (c.tapeA z) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (y.tapeA z)=stationaryTaggedSlotOld hp (c.tapeA z)) ∧
    (∀ z,stationaryTaggedSlotLast (y.tapeA z)=stationaryTaggedSlotLast (c.tapeA z)) := by
  intro T y tuple
  obtain ⟨_,_,_,_,_,_,copied,outside⟩ := texOriginalDirectSuffixSelectedLaneStageMeasured hp hd hh hr E
    lane n pos c start last ownsA ownsB writeA leaseA leaseB n (Nat.le_refl _)
  have word (i : Nat) (h : i<n) (j : Fin k) :
      tuple (y.tapeA (c.headA+Int.ofNat i)) j=
        if j=lane then texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane
        else tuple (c.tapeA (c.headA+Int.ofNat i)) j := by
    let x := c.tapeA (c.headA+Int.ofNat i)
    let p := texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane
    let v := texOriginalWriteRetainedTrack E lane p (stationaryTaggedSlotData hp x)
    have written : y.tapeA (c.headA+Int.ofNat i)=stationaryTaggedSlotPut hp x v (stationaryTaggedSlotLast x) :=
      copied i h
    unfold tuple
    rw [written,(stationaryTaggedSlotPutFields hp x v (stationaryTaggedSlotLast x)).2.1]
    exact texOriginalWriteRetainedTrackFields E lane j p (stationaryTaggedSlotData hp x)
  have hold {N : Nat} (f : Fin (2*(p*h)) → Fin N)
      (protect : ∀ x v,f (stationaryTaggedSlotPut hp x v (stationaryTaggedSlotLast x))=f x) :
      ∀ z,f (y.tapeA z)=f (c.tapeA z) := by
    classical
    intro z
    by_cases here : ∃ i<n,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := here
      rw [copied i hi]
      exact protect _ _
    · rw [outside z (fun i hi eq=>here ⟨i,hi,eq⟩)]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    exact (word i hi lane).trans (ite_eq_left rfl)
  · intro j neq z
    classical
    by_cases here : ∃ i<n,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := here
      exact (word i hi j).trans (ite_eq_right neq)
    · rw [outside z (fun i hi eq=>here ⟨i,hi,eq⟩)]
  · exact hold (stationaryTaggedSlotOld hp)
      (fun x v=>(stationaryTaggedSlotPutFields hp x v (stationaryTaggedSlotLast x)).1)
  · exact hold stationaryTaggedSlotLast
      (fun x v=>(stationaryTaggedSlotPutFields hp x v (stationaryTaggedSlotLast x)).2.2)

end TwoTapes.Physical.Preparation
