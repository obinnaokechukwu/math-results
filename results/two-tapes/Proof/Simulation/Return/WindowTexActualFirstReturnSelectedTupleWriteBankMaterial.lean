module
public import WindowTexActualFirstReturnSelectedTupleWriteMeasuredMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Pack the actual selected tuple writer's verified all-prefix
trajectory as a first-hit physical write bank. Keeps the final
actual data and independent stationary fields; no extra replay. -/
theorem texActualFirstReturnSelectedTupleWriteBankMaterial {a b p r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃(Fin k→Fin g×Bool))
    (n : Nat) (pos : 0<n)
    (seed : Configuration 2 (2*TexSelectedAllocatorFullA p a) (r*TexOriginalSharedFrameB p b)) (start : seed.state=0)
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<n,ownsA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i<n,ownsB (seed.headB+Int.ofNat i) ∧ writesB (seed.headB+Int.ofNat i)) :
    let projectA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)
    let edge:=fun w=>stationaryTaggedSlotLast (projectA w)
    let data:=fun w=>stationaryTaggedSlotData hp (projectA w)
    (∀ i<n,edge (seed.tapeA (seed.headA+Int.ofNat i))=(if i+1=n then 1 else 0)) →
    let T:=texActualFirstReturnTupleWriteTableMaterial data edge (texActualFirstReturnTuplePutMaterial hp hd hh hr gr E)
    let out:=run T seed n
    TexOriginalMeasuredWriteBank T seed n out ownsA ownsB ∧
    out.state=1 ∧ out.headA=seed.headA+Int.ofNat (n-1) ∧ out.headB=seed.headB+Int.ofNat (n-1) ∧
    out.tapeA=seed.tapeA ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (seed.headB+Int.ofNat i))=
      data (seed.tapeA (seed.headA+Int.ofNat i))) ∧
    (∀ z,texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (seed.tapeB z) ∧
      stationarySlotPayload gr (out.tapeB z)=stationarySlotPayload gr (seed.tapeB z) ∧
      texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)=texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (seed.tapeB z)) ∧
    (∀ z,(∀ i<n,z≠seed.headB+Int.ofNat i) → out.tapeB z=seed.tapeB z) := by
  intro projectA edge data source T out
  have actual:=texActualFirstReturnSelectedTupleWriteMeasuredMaterial hp hd hh hr gr E n pos seed start source ownsA ownsB writesB leaseA leaseB
  obtain ⟨state,headA,headB,tapeA,_ownA,_ownB,_words,outside,dataRead,fields⟩:=actual n le_rfl
  have done : out.state=1 := by rw [ite_eq_left rfl] at state; exact state
  have endA : out.headA=seed.headA+Int.ofNat (n-1) := by
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at headA
    exact headA
  have endB : out.headB=seed.headB+Int.ofNat (n-1) := by
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at headB
    exact headB
  refine ⟨?_,done,endA,endB,tapeA,dataRead,fields,outside⟩
  refine ⟨?_,rfl,?_⟩
  · intro t ht bad
    have before : (run T seed t).state=(if t=n then 1 else 0) := (actual t ht.le).1
    rw [ite_eq_right (Nat.ne_of_lt ht)] at before
    rw [before,done] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  · intro t ht
    have f:=actual t ht
    exact ⟨f.2.2.2.2.1,f.2.2.2.2.2.1⟩

end TwoTapes.Physical.Preparation
