module
public import WindowTexActualLateReadbackWritebackViewCustodyMaterial
public import WindowTexOriginalActualCarrierLateDirectReadback
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual complete returned record readback. The real B datum
enters the writer's physical view, every A immutable old word
and endpoint is preserved at every paid prefix, and B is unchanged.
No independent assumed decoded record. -/
theorem texActualLateDirectReadbackMeasuredWithWriterCustodyMaterial {p h b r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (c:Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b)) (entry:c.state=0)
    (n:Nat) (pos:0<n)
    (endChart:∀ i<n,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      if i+1=n then (1:Fin 2) else 0)
    (ownsA ownsB writeA:Int→Prop)
    (grantA:∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (grantB:∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    let AV:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let copy:=texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let T:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable AV copy)
    let R:=run T c
    let A:=fun i=>c.headA+Int.ofNat i
    let B:=fun i=>c.headB+Int.ofNat i
    let datum:=fun i=>stationaryTaggedSlotData hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr (c.tapeB (B i))))))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z,stationaryTaggedSlotOld hp (V ((R t).tapeA z))=stationaryTaggedSlotOld hp (V (c.tapeA z))) ∧
      (∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
      (∀ i<t,stationaryTaggedSlotData hp (V ((R t).tapeA (A i)))=datum i) ∧
      (∀ z,(∀ i<t,z≠A i)→(R t).tapeA z=c.tapeA z) := by
  intro AV V copy T R A B datum t cap
  obtain ⟨mode,ha,hb,held,oa,ob,written,outside⟩:=
    texOriginalActualCarrierLateDirectReadback hp hd hh hr gr c n pos entry endChart ownsA ownsB writeA grantA grantB t cap
  have letter (i:Nat) (hi:i<t) :
      stationaryTaggedSlotOld hp (V ((R t).tapeA (A i)))=stationaryTaggedSlotOld hp (V (c.tapeA (A i))) ∧
      stationaryTaggedSlotData hp (V ((R t).tapeA (A i)))=datum i ∧
      stationarySlotPayload (by decide : 0<2) ((R t).tapeA (A i))=stationarySlotPayload (by decide : 0<2) (c.tapeA (A i)) := by
    have wrote:(R t).tapeA (A i)=AV.symm
      (stationarySlotWord (texOriginalDirectEndpointBit (AV (c.tapeA (A i))))
        (stationaryTaggedSlotPut hp (texOriginalDirectEndpointOld (AV (c.tapeA (A i)))) (datum i)
          (stationaryTaggedSlotLast (texOriginalDirectEndpointOld (AV (c.tapeA (A i))))))) := written i hi
    rw [wrote]
    exact texActualLateReadbackWordCustodyMaterial hp (c.tapeA (A i)) (datum i)
  refine ⟨mode,ha,hb,held,oa,ob,?_,?_,fun i hi=>(letter i hi).2.1,outside⟩
  · intro z
    by_cases hit:∃ i<t,z=A i
    · obtain ⟨i,hi,rfl⟩:=hit
      exact (letter i hi).1
    · have eq:(R t).tapeA z=c.tapeA z := outside z (fun i hi equal=>hit ⟨i,hi,equal⟩)
      rw [eq]
  · intro z
    by_cases hit:∃ i<t,z=A i
    · obtain ⟨i,hi,rfl⟩:=hit
      exact (letter i hi).2.2
    · have eq:(R t).tapeA z=c.tapeA z := outside z (fun i hi equal=>hit ⟨i,hi,equal⟩)
      rw [eq]

end TwoTapes.Physical.Preparation
