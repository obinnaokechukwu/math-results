module
public import WindowTexOriginalLateDirectReadbackMeasured
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalFixedGuidePlaneOldRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual readback row on the once-chosen original carrier, with
the external B record-left and guide plane held exactly. -/
theorem texOriginalActualCarrierLateDirectReadback {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (gr : 0<r) (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (n : Nat) (pos : 0<n) (entry : c.state=0)
    (endChart : ∀ i<n,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=n then (1 : Fin 2) else 0))
    (ownsA ownsB writeA : Int → Prop)
    (grantA : ∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (grantB : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy := texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let bank := texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view copy)
    let R := run bank c
    let A := fun i : Nat=>c.headA+Int.ofNat i
    let B := fun i : Nat=>c.headB+Int.ofNat i
    let stage := fun i : Nat=>
      let x := view (c.tapeA (A i))
      let raw := texOriginalDirectEndpointOld x
      let y := stationarySlotOld gr (c.tapeB (B i))
      let word := stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y)))
      stationarySlotWord (texOriginalDirectEndpointBit x) (stationaryTaggedSlotPut hp raw word (stationaryTaggedSlotLast raw))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeA (A i)=view.symm (stage i)) ∧
      (∀ z,(∀ i<t,z≠A i) → (R t).tapeA z=c.tapeA z) := by
  intro view copy bank R A B stage t cap
  let rawCfg := texOriginalFixedGuidePlaneOldProject gr c
  let x := texOriginalDirectAViewConfiguration view rawCfg
  let Q := run copy x
  have chart (i : Nat) (hi : i<n) :
      texOriginalDirectEndpointBit (x.tapeA (x.headA+Int.ofNat i))=
        (if i+1=n then (1 : Fin 2) else 0) :=
    (texOriginalDirectActualAFieldOrderEndpoint hp (c.tapeA (c.headA+Int.ofNat i))).trans (endChart i hi)
  obtain ⟨state,ha,hb,held,oa,ob,writes,off⟩ :=
    texOriginalLateDirectReadbackMeasured hp hd hh hr n pos x entry chart ownsA ownsB writeA grantA grantB t cap
  have same : texOriginalDirectAViewConfiguration view
      (texOriginalFixedGuidePlaneOldProject gr (R t))=Q t :=
    (congrArg (texOriginalDirectAViewConfiguration view)
      (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view copy) c t).1).trans
      (texOriginalDirectAViewRun view copy rawCfg t)
  have stateEq : (R t).state=(Q t).state := congrArg Configuration.state same
  have aEq : (R t).headA=(Q t).headA := congrArg Configuration.headA same
  have bEq : (R t).headB=(Q t).headB := congrArg Configuration.headB same
  have aWord (z : Int) : view ((R t).tapeA z)=(Q t).tapeA z :=
    congrArg (fun w=>w.tapeA z) same
  have bWord (z : Int) : stationarySlotOld gr ((R t).tapeB z)=(Q t).tapeB z :=
    congrArg (fun w=>w.tapeB z) same
  refine ⟨stateEq.trans state,aEq.trans ha,bEq.trans hb,?_,aEq.symm ▸ oa,bEq.symm ▸ ob,?_,?_⟩
  · funext z
    apply (texEpochActualSlotSplit gr).injective
    apply Prod.ext
    · exact (bWord z).trans (congrFun held z)
    · exact (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view copy) c t).2 z
  · intro i hi
    apply view.injective
    rw [Equiv.apply_symm_apply]
    exact (aWord (A i)).trans (writes i hi)
  · intro z outside
    apply view.injective
    exact (aWord z).trans (off z outside)

end TwoTapes.Physical.Preparation
