module
public import WindowTexOriginalActualEmittedRuntimeMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalActualEmittedCountCover (counts : Nat→Nat) (n d : Nat)
    (within : d<texOriginalActualEmittedCount counts n) :
    ∃ i<n,∃ t<counts i,d=texOriginalActualEmittedCount counts i+t := by
  induction n with
  | zero => simp [texOriginalActualEmittedCount] at within
  | succ n ih =>
    by_cases old : d<texOriginalActualEmittedCount counts n
    · obtain ⟨i,hi,t,ht,eq⟩ := ih old
      exact ⟨i,by omega,t,ht,eq⟩
    · change d<texOriginalActualEmittedCount counts n+counts n at within
      exact ⟨n,by omega,d-texOriginalActualEmittedCount counts n,by omega,by omega⟩

/-- Decode every actually written emitted column and all exterior
columns. This is a direct consequence of physical byte readback;
the A validity bit cannot become a logical head mark, and the
other raw outer guide plane remains unchanged at every address. -/
theorem texOriginalActualEmittedRuntimeDecodedFields {p h b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (dir : Motion)
    (c : Configuration 8 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (y : Configuration 8 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (A1 : Int) (start n K m : Nat) (counts : Nat→Nat)
    (written : ∀ i<n,∀ t<counts i,y.tapeB (signedRulerAddress c.headB dir (texOriginalActualEmittedCount counts i+t))=
      texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane
      (texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).1
      (c.tapeB (signedRulerAddress c.headB dir (texOriginalActualEmittedCount counts i+t))))
    (outside : ∀ z,(∀ d<texOriginalActualEmittedCount counts n,z≠signedRulerAddress c.headB dir d)→
      y.tapeB z=c.tapeB z) :
    let word := fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr w) j
    let B := signedRulerAddress c.headB dir
    let C := texOriginalActualEmittedCount counts
    (∀ i<n,∀ t<counts i,word (y.tapeB (B (C i+t))) lane=
      ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).1,false)) ∧
    (∀ z,∀ j,j≠lane→word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,stationarySlotPayload gr (y.tapeB z)=stationarySlotPayload gr (c.tapeB z)) := by
  intro word B C
  have fields (i : Nat) (hi : i<n) (t : Nat) (ht : t<counts i) :
      stationarySlotPayload gr (y.tapeB (B (C i+t)))=stationarySlotPayload gr (c.tapeB (B (C i+t))) ∧
      ∀ j,word (y.tapeB (B (C i+t))) j=
        if j=lane then ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((start+i)*(K*m))+Int.ofNat t)) lane).1,false)
        else word (c.tapeB (B (C i+t))) j := by
    rw [written i hi t ht]
    exact texOriginalActualEmittedStationaryLanePutFields hp hd hh hr gr E lane _ _
  refine ⟨?_,?_,?_⟩
  · intro i hi t ht
    exact ((fields i hi t ht).2 lane).trans (ite_eq_left rfl)
  · intro z j off
    by_cases cell : ∃ d<C n,z=B d
    · obtain ⟨d,hd,eq⟩ := cell
      obtain ⟨i,hi,t,ht,loc⟩ := texOriginalActualEmittedCountCover counts n d hd
      rw [eq,loc]
      exact ((fields i hi t ht).2 j).trans (ite_eq_right off)
    · rw [outside z (fun d hd eq=>cell ⟨d,hd,eq⟩)]
  · intro z
    by_cases cell : ∃ d<C n,z=B d
    · obtain ⟨d,hd,eq⟩ := cell
      obtain ⟨i,hi,t,ht,loc⟩ := texOriginalActualEmittedCountCover counts n d hd
      rw [eq,loc]
      exact (fields i hi t ht).1
    · rw [outside z (fun d hd eq=>cell ⟨d,hd,eq⟩)]

end TwoTapes.Physical.Preparation
