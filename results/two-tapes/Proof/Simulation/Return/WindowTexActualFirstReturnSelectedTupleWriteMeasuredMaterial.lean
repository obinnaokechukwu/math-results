module
public import WindowTexActualFirstReturnTupleWriteMeasuredMaterial
public import WindowTexActualFirstReturnTuplePutMaterial
public import WindowTexActualFirstReturnSelectedStageAViewMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualFirstReturnSelectedTupleWriteMeasuredMaterial {a b p r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (n : Nat) (pos : 0<n)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p a) (r*TexOriginalSharedFrameB p b)) (start : seed.state=0)
    (source : ∀ i<n,(fun w : Fin (2*TexSelectedAllocatorFullA p a)=>stationaryTaggedSlotLast (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w))) (seed.tapeA (seed.headA+Int.ofNat i))=
      (if i+1=n then (1:Fin 2) else 0))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<n,ownsA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (seed.headB+Int.ofNat i) ∧ writesB (seed.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnTupleWriteTableMaterial (fun w : Fin (2*TexSelectedAllocatorFullA p a)=>stationaryTaggedSlotData hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w))) (fun w : Fin (2*TexSelectedAllocatorFullA p a)=>stationaryTaggedSlotLast (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w))) (texActualFirstReturnTuplePutMaterial hp hd hh hr gr E)
    let R:=run T seed
    let A:=fun i=>seed.headA+Int.ofNat i
    let B:=fun i=>seed.headB+Int.ofNat i
    let write:=fun i=>(texActualFirstReturnTuplePutMaterial hp hd hh hr gr E) (seed.tapeB (B i)) ((fun w : Fin (2*TexSelectedAllocatorFullA p a)=>stationaryTaggedSlotData hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w))) (seed.tapeA (A i)))
    ∀ t≤n,(R t).state=(if t=n then 1 else 0) ∧
      (R t).headA=A (min t (n-1)) ∧ (R t).headB=B (min t (n-1)) ∧
      (R t).tapeA=seed.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ i<t,(R t).tapeB (B i)=write i) ∧
      (∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=seed.tapeB z) ∧
      (∀ i<t,texActualFirstReturnBDataMaterial hp hd hh hr gr ((R t).tapeB (B i))=
        stationaryTaggedSlotData hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) (seed.tapeA (A i))))) ∧
      (∀ z,texActualFirstReturnBEndMaterial hd hh hr gr ((R t).tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (seed.tapeB z) ∧
        stationarySlotPayload gr ((R t).tapeB z)=stationarySlotPayload gr (seed.tapeB z) ∧
        texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr ((R t).tapeB z)=texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (seed.tapeB z)) := by
  intro T R A B write t bound
  obtain ⟨state,headA,headB,tapeA,ownA,ownB,wrote,outside⟩:=texActualFirstReturnTupleWriteMeasuredMaterial
    (fun w : Fin (2*TexSelectedAllocatorFullA p a)=>stationaryTaggedSlotData hp (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)))
    (fun w : Fin (2*TexSelectedAllocatorFullA p a)=>stationaryTaggedSlotLast (texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)))
    (texActualFirstReturnTuplePutMaterial hp hd hh hr gr E) n pos seed start source ownsA ownsB writesB leaseA leaseB t bound
  refine ⟨state,headA,headB,tapeA,ownA,ownB,wrote,outside,?_,?_⟩
  · intro i hi
    have physical : (R t).tapeB (B i)=write i := wrote i hi
    rw [physical]
    exact (texActualFirstReturnTuplePutFieldsMaterial hp hd hh hr gr E _ _).1
  · intro z
    by_cases hit : ∃ i<t,z=B i
    · obtain ⟨i,hi,eq⟩:=hit
      have physical : (R t).tapeB (B i)=write i := wrote i hi
      rw [eq,physical]
      exact (texActualFirstReturnTuplePutFieldsMaterial hp hd hh hr gr E _ _).2
    · have off : ∀ i<t,z≠B i := fun i hi eq=>hit ⟨i,hi,eq⟩
      have physical : (R t).tapeB z=seed.tapeB z := outside z off
      rw [physical]
      exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
