module
public import WindowTexOriginalDirectEndpointReservedA
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual direct B→A selected lane sweep. The current stationary
source-left came from the measured marked-head seek and −2m stroke.
Only the actual destination endpoint terminates the copy. -/
theorem texOriginalDirectEndpointSelectedStageMeasured {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (n : Nat) (pos : 0<n)
    (c : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b)) (start : c.state=0)
    (last : ∀ i<n,texOriginalDirectEndpointBit (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalDirectEndpointSelectedStageTable hp hd hh hr E lane
    let R := run T c
    let A := fun i : Nat=>c.headA+Int.ofNat i
    let B := fun i : Nat=>c.headB+Int.ofNat i
    let stage := fun i : Nat =>
      let x := c.tapeA (A i)
      let y := c.tapeB (B i)
      let raw := texOriginalDirectEndpointOld x
      let v := texOriginalWriteRetainedTrack E lane (texSharedWindowLaneWord hp hd hh hr E y lane)
        (stationaryTaggedSlotData hp raw)
      stationarySlotWord (texOriginalDirectEndpointBit x) (stationaryTaggedSlotPut hp raw v (stationaryTaggedSlotLast raw))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=stage i) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z) := by
  intro T R A B stage t cap
  have inject (i j : Nat) (eq : A i=A j) : i=j := by
    change c.headA+(i:Int)=c.headA+(j:Int) at eq
    exact Int.natCast_inj.mp (Int.add_left_cancel eq)
  have echo {b₀ : Nat} (f : Int → Fin b₀) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases same : i=z <;> simp [overwrite,same]
  induction t with
  | zero =>
    have a0 : A 0=c.headA := Int.add_zero _
    have b0 : B 0=c.headB := Int.add_zero _
    refine ⟨?_,?_,?_,rfl,?_,?_,?_,fun _ _=>rfl⟩
    · change c.state=_
      rw [start,ite_eq_right (Nat.ne_of_lt pos)]
    · rw [Nat.zero_min,a0]
      rfl
    · rw [Nat.zero_min,b0]
      rfl
    · change ownsA c.headA
      have held : ownsA (A 0) := (leaseA 0 pos).1
      rw [a0] at held
      exact held
    · change ownsB c.headB
      have held : ownsB (B 0) := leaseB 0 pos
      rw [b0] at held
      exact held
    · intro i impossible
      exact (Nat.not_lt_zero _ impossible).elim
  | succ t ih =>
    have ht : t<n := by omega
    obtain ⟨live,ha,hb,bHeld,_,_,wrote,outside⟩ := ih (Nat.le_of_lt ht)
    rw [ite_eq_right (Nat.ne_of_lt ht)] at live
    have idx : min t (n-1)=t := by omega
    rw [idx] at ha hb
    have unwritten : (R t).tapeA (A t)=c.tapeA (A t) :=
      outside _ (fun i lt eq=>(Nat.ne_of_gt lt) (inject t i eq))
    have row :
        T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
        ⟨if t+1=n then 1 else 0,stage t,c.tapeB (B t),
          if t+1=n then .stay else .right,if t+1=n then .stay else .right⟩ := by
      rw [live,ha,hb,unwritten,bHeld]
      have cell : texOriginalDirectEndpointBit (c.tapeA (A t))=(if t+1=n then 1 else 0) := last t ht
      by_cases stop : t+1=n
      · have bit : texOriginalDirectEndpointBit (c.tapeA (A t))=1 := by rw [cell,ite_eq_left stop]
        simp [T,texOriginalDirectEndpointSelectedStageTable,bit,stop,stage]
      · have bit : texOriginalDirectEndpointBit (c.tapeA (A t))≠1 := by
          rw [cell,ite_eq_right stop]
          decide
        simp [T,texOriginalDirectEndpointSelectedStageTable,bit,stop,stage]
    have next : R (t+1)=
        ⟨if t+1=n then 1 else 0,overwrite (R t).tapeA (A t) (stage t),c.tapeB,
          A (min (t+1) (n-1)),B (min (t+1) (n-1))⟩ := by
      change step T (R t)=_
      unfold step
      dsimp only
      rw [row,ha,hb,bHeld,echo]
      by_cases stop : t+1=n
      · have eq : min (t+1) (n-1)=t := by omega
        rw [ite_eq_left stop,ite_eq_left stop,eq]
        change (⟨1,overwrite (R t).tapeA (A t) (stage t),c.tapeB,A t+0,B t+0⟩ :
          Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))=_
        rw [Int.add_zero,Int.add_zero]
      · have eq : min (t+1) (n-1)=t+1 := by omega
        have aN : A t+1=A (t+1) := by
          change c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1)
          exact (Int.add_assoc _ _ _).trans
            (congrArg (fun z : Int=>c.headA+z) (Int.natCast_add_one t).symm)
        have bN : B t+1=B (t+1) := by
          change c.headB+Int.ofNat t+1=c.headB+Int.ofNat (t+1)
          exact (Int.add_assoc _ _ _).trans
            (congrArg (fun z : Int=>c.headB+z) (Int.natCast_add_one t).symm)
        rw [ite_eq_right stop,ite_eq_right stop,eq]
        change (⟨0,overwrite (R t).tapeA (A t) (stage t),c.tapeB,A t+1,B t+1⟩ :
          Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))=_
        rw [aN,bN]
    rw [next]
    have within : min (t+1) (n-1)<n := by omega
    refine ⟨rfl,rfl,rfl,rfl,(leaseA _ within).1,leaseB _ within,?_,?_⟩
    · intro i hi
      change overwrite (R t).tapeA (A t) (stage t) (A i)=stage i
      by_cases eq : i=t
      · subst i
        simp [overwrite]
      · rw [overwrite,ite_eq_right (fun eqA=>eq (inject i t eqA))]
        exact wrote _ (by omega)
    · intro z off
      change overwrite (R t).tapeA (A t) (stage t) z=c.tapeA z
      rw [overwrite,ite_eq_right (off t (by omega))]
      exact outside z (fun i hi=>off i (by omega))

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texOriginalDirectEndpointActualLaneFields {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k) (n : Nat) (pos : 0<n)
    (c : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b)) (start : c.state=0)
    (last : ∀ i<n,texOriginalDirectEndpointBit (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let T := texOriginalDirectEndpointSelectedStageTable hp hd hh hr E lane
    let y := run T c n
    let tuple := fun z=>E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld z))
    (∀ i<n,tuple (y.tapeA (c.headA+Int.ofNat i)) lane=
      texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane) ∧
    (∀ j : Fin k,j≠lane → ∀ z,tuple (y.tapeA z) j=tuple (c.tapeA z) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (y.tapeA z))=stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (c.tapeA z))) ∧
    (∀ z,stationaryTaggedSlotLast (texOriginalDirectEndpointOld (y.tapeA z))=
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld (c.tapeA z))) ∧
    (∀ z,texOriginalDirectEndpointBit (y.tapeA z)=texOriginalDirectEndpointBit (c.tapeA z)) := by
  intro T y tuple
  obtain ⟨_,_,_,_,_,_,copied,outside⟩ := texOriginalDirectEndpointSelectedStageMeasured hp hd hh hr E
    lane n pos c start last ownsA ownsB writeA leaseA leaseB n (Nat.le_refl _)
  have oldWord (i : Nat) (hi : i<n) :
      let x := c.tapeA (c.headA+Int.ofNat i)
      let raw := texOriginalDirectEndpointOld x
      let p := texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane
      let v := texOriginalWriteRetainedTrack E lane p (stationaryTaggedSlotData hp raw)
      texOriginalDirectEndpointOld (y.tapeA (c.headA+Int.ofNat i))=
        stationaryTaggedSlotPut hp raw v (stationaryTaggedSlotLast raw) := by
    intro x raw p v
    have written : y.tapeA (c.headA+Int.ofNat i)=
        stationarySlotWord (texOriginalDirectEndpointBit x)
          (stationaryTaggedSlotPut hp raw v (stationaryTaggedSlotLast raw)) := copied i hi
    rw [written]
    exact stationarySlotOld_word (by decide) _ _
  have word (i : Nat) (h : i<n) (j : Fin k) :
      tuple (y.tapeA (c.headA+Int.ofNat i)) j=
        if j=lane then texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane
        else tuple (c.tapeA (c.headA+Int.ofNat i)) j := by
    let x := texOriginalDirectEndpointOld (c.tapeA (c.headA+Int.ofNat i))
    let p := texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane
    let v := texOriginalWriteRetainedTrack E lane p (stationaryTaggedSlotData hp x)
    have written : texOriginalDirectEndpointOld (y.tapeA (c.headA+Int.ofNat i))=
        stationaryTaggedSlotPut hp x v (stationaryTaggedSlotLast x) := oldWord i h
    unfold tuple
    rw [written,(stationaryTaggedSlotPutFields hp x v (stationaryTaggedSlotLast x)).2.1]
    exact texOriginalWriteRetainedTrackFields E lane j p (stationaryTaggedSlotData hp x)
  have hold {N : Nat} (f : Fin (2*(p*h)) → Fin N)
      (protect : ∀ x v,f (stationaryTaggedSlotPut hp x v (stationaryTaggedSlotLast x))=f x) :
      ∀ z,f (texOriginalDirectEndpointOld (y.tapeA z))=f (texOriginalDirectEndpointOld (c.tapeA z)) := by
    classical
    intro z
    by_cases here : ∃ i<n,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := here
      rw [oldWord i hi]
      exact protect _ _
    · rw [outside z (fun i hi eq=>here ⟨i,hi,eq⟩)]
  refine ⟨?_,?_,?_,?_,?_⟩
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

  · intro z
    classical
    by_cases here : ∃ i<n,z=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=here
      let x:=c.tapeA (c.headA+Int.ofNat i)
      let raw:=texOriginalDirectEndpointOld x
      let picked:=texSharedWindowLaneWord hp hd hh hr E (c.tapeB (c.headB+Int.ofNat i)) lane
      let v:=texOriginalWriteRetainedTrack E lane picked (stationaryTaggedSlotData hp raw)
      have written : y.tapeA (c.headA+Int.ofNat i)=
          stationarySlotWord (texOriginalDirectEndpointBit x)
            (stationaryTaggedSlotPut hp raw v (stationaryTaggedSlotLast raw)) := copied i hi
      rw [written]
      exact stationarySlotPayload_word (by decide : 0<2) _ _
    · rw [outside z (fun i hi eq=>here ⟨i,hi,eq⟩)]

end TwoTapes.Physical.Preparation
