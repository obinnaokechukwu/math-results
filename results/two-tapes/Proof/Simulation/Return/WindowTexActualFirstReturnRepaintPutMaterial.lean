module
public import WindowTexSelectedStartupDeepCountFields
public import WindowTexActualSelectedAllocatorProtectedFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A returned first slot is repainted from the protected short ruler,
not from any of its old endpoint bits. The actual selected raw nav
writer restores its A1 origin, and the distinct outer endpoint plane
is freshly painted high at precisely the final cell of the slot.
All other raw fields survive the actual writer. -/
def texActualFirstReturnRepaintPutMaterial {r a : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) (lo hi : Bool) :
    Fin (2*TexSelectedAllocatorFullA r a) :=
  stationarySlotWord (if hi then (1:Fin 2) else 0)
    (texSelectedAllocatorNavPut ha0 hN hw ha hA hr true (stationarySlotOld (by decide : 0<2) w) lo hi)

/-- All raw selected fields protected by the original allocator law
are still protected on the actual parent repaint. The final outer
edge is fresh; it is intentionally not treated as a static field. -/
theorem texActualFirstReturnRepaintPutFieldsMaterial {r a : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (2*TexSelectedAllocatorFullA r a)) (lo hi : Bool) :
    let W:=texActualFirstReturnRepaintPutMaterial ha0 hN hw ha hA hr w lo hi
    let old:=stationarySlotOld (by decide : 0<2) w
    let fresh:=stationarySlotOld (by decide : 0<2) W
    let nav:=texSelectedAllocatorNavRead hN hw ha hA hr
    let keepA:=texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
    stationarySlotPayload (by decide : 0<2) W=(if hi then 1 else 0) ∧
    rulerLowBit (unitRulerBits (nav fresh))=lo ∧ rulerHighBit (unitRulerBits (nav fresh))=hi ∧
    texSelectedAllocatorRawOrigin ha0 (nav fresh)=lo ∧
    keepA fresh=keepA old ∧
    texSelectedStartupDeepA ha0 hN hw ha hA hr fresh=texSelectedStartupDeepA ha0 hN hw ha hA hr old := by
  intro W old fresh nav keepA
  let raw:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr true old lo hi
  let edge : Fin 2:=if hi then 1 else 0
  have outEq : W=stationarySlotWord edge raw := rfl
  have inner : fresh=raw := by
    change stationarySlotOld (by decide : 0<2) W=raw
    rw [outEq]
    exact stationarySlotOld_word (by decide : 0<2) edge raw
  have outer : stationarySlotPayload (by decide : 0<2) W=edge := by
    rw [outEq]
    exact stationarySlotPayload_word (by decide : 0<2) edge raw
  have fields:=texSelectedAllocatorNavPutFields ha0 hN hw ha hA hr true old lo hi
  have hold:=texSelectedAllocatorProtectedAPut ha0 hN hw ha hA hr true old lo hi
  obtain ⟨body,bits,origin,_,_,_,_⟩:=fields
  refine ⟨outer,?_,?_,?_,?_,?_⟩
  · rw [inner]
    exact (congrArg rulerLowBit bits).trans (rulerTwoBitsRead lo hi).1
  · rw [inner]
    exact (congrArg rulerHighBit bits).trans (rulerTwoBitsRead lo hi).2
  · rw [inner]
    exact origin
  · rw [inner]
    exact hold
  · rw [inner]
    exact body

end TwoTapes.Physical.Preparation
