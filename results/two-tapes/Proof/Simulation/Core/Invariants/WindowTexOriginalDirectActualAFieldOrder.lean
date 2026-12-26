module
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- View the exact same allocator/donor components in the layout
expected by the compact logical staging row. Only digit positions in
the *scan view* are permuted; the physical carrier remains the fixed
original allocator word. -/
def texOriginalDirectOldAFieldOrder {p h : Nat} (hp : 0<p) :
    Fin (2*(2*(p*h))) ≃ Fin (2*(p*(2*h))) where
  toFun x :=
    let outer := texEpochActualSlotSplit (by decide : 0<2) x
    let middle := texEpochActualSlotSplit (by decide : 0<2) outer.1
    let payload := texEpochActualSlotSplit hp middle.1
    stationarySlotWord outer.2 (stationarySlotWord payload.2 (stationarySlotWord middle.2 payload.1))
  invFun x :=
    let outer := texEpochActualSlotSplit (by decide : 0<2) x
    let payload := texEpochActualSlotSplit hp outer.1
    let middle := texEpochActualSlotSplit (by decide : 0<2) payload.1
    stationarySlotWord outer.2 (stationarySlotWord middle.2 (stationarySlotWord payload.2 middle.1))
  left_inv := by
    intro x
    let O := texEpochActualSlotSplit (b:=2*(p*h)) (by decide : 0<2)
    let M := texEpochActualSlotSplit (b:=p*h) (by decide : 0<2)
    let P := texEpochActualSlotSplit (b:=h) hp
    have outer : stationarySlotWord (O x).2 (O x).1=x := O.symm_apply_apply x
    have middle : stationarySlotWord (M (O x).1).2 (M (O x).1).1=(O x).1 :=
      M.symm_apply_apply (O x).1
    have payload : stationarySlotWord (P (M (O x).1).1).2 (P (M (O x).1).1).1=(M (O x).1).1 :=
      P.symm_apply_apply (M (O x).1).1
    change stationarySlotWord _ (stationarySlotWord _ (stationarySlotWord _ _))=x
    simp only [texEpochActualSlotSplit,Equiv.coe_fn_mk,stationarySlotOld_word,stationarySlotPayload_word]
    change stationarySlotWord (O x).2
      (stationarySlotWord (M (O x).1).2 (stationarySlotWord (P (M (O x).1).1).2 (P (M (O x).1).1).1))=x
    rw [payload,middle,outer]
  right_inv := by
    intro x
    let O := texEpochActualSlotSplit (b:=p*(2*h)) (by decide : 0<2)
    let P := texEpochActualSlotSplit (b:=2*h) hp
    let M := texEpochActualSlotSplit (b:=h) (by decide : 0<2)
    have outer : stationarySlotWord (O x).2 (O x).1=x := O.symm_apply_apply x
    have payload : stationarySlotWord (P (O x).1).2 (P (O x).1).1=(O x).1 :=
      P.symm_apply_apply (O x).1
    have middle : stationarySlotWord (M (P (O x).1).1).2 (M (P (O x).1).1).1=(P (O x).1).1 :=
      M.symm_apply_apply (P (O x).1).1
    change stationarySlotWord _ (stationarySlotWord _ (stationarySlotWord _ _))=x
    simp only [texEpochActualSlotSplit,Equiv.coe_fn_mk,stationarySlotOld_word,stationarySlotPayload_word]
    change stationarySlotWord (O x).2
      (stationarySlotWord (P (O x).1).2 (stationarySlotWord (M (P (O x).1).1).2 (M (P (O x).1).1).1))=x
    rw [middle,payload,outer]

/-- Apply the argument to the one true external endpoint plane; the
newly authored endpoint is not moved into an ancestor-observed bit. -/
def texOriginalDirectActualAFieldOrder {p h : Nat} (hp : 0<p) :
    Fin (2*(2*(2*(p*h)))) ≃ Fin (TexOriginalDirectEndpointA (2*(p*(2*h)))) where
  toFun w := stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2) w))
  invFun w := stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    ((texOriginalDirectOldAFieldOrder hp).symm (stationarySlotOld (by decide : 0<2) w))
  left_inv := by
    intro w
    simp only [stationarySlotOld_word,stationarySlotPayload_word,Equiv.symm_apply_apply]
    exact (texEpochActualSlotSplit (by decide : 0<2)).symm_apply_apply w
  right_inv := by
    intro w
    simp only [stationarySlotOld_word,stationarySlotPayload_word,Equiv.apply_symm_apply]
    exact (texEpochActualSlotSplit (by decide : 0<2)).symm_apply_apply w

theorem texOriginalDirectActualAFieldOrderEndpoint {p h : Nat} (hp : 0<p)
    (w : Fin (2*(2*(2*(p*h))))) :
    texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp w)=
      stationarySlotPayload (by decide : 0<2) w :=
  stationarySlotPayload_word (by decide) _ _

end TwoTapes.Physical.Preparation
