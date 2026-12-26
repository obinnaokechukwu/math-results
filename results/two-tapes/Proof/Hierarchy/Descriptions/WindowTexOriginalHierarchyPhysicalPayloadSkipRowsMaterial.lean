module
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A rejected key does not execute its payload. The actual
description head crosses its five unary fields, with all other
physical heads parked, all tapes echoed, and a finite delimiter
count. Five is fixed by the ordinary two-tape instruction
grammar, not by the interpreted description's alphabet size. -/
def texHierarchyPhysicalPayloadSkipTableMaterial {p : Nat} (tableHead : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 7) (Option Bool):=
  fun st xs=>
    if live : st.val<5 then
      match xs tableHead with
      | some true=>⟨st,xs,fun i=>if i=tableHead then .right else .stay⟩
      | some false=>⟨⟨st.val+1,by omega⟩,xs,fun i=>if i=tableHead then .right else .stay⟩
      | none=>⟨6,xs,fun _=>.stay⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyPhysicalPayloadSkipMarkMaterial {p : Nat} (tableHead : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (live : c.state.val<5) (mark : c.tape (tableHead,c.heads tableHead)=some true):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead) c=
      ⟨c.state,fun i=>c.heads i+((if i=tableHead then .right else .stay):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  simp [texHierarchyPhysicalPayloadSkipTableMaterial,texHierarchyOrdinaryScanMaterial,live,mark]

theorem texHierarchyPhysicalPayloadSkipDelimiterMaterial {p : Nat} (tableHead : Fin p)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 7) (Option Bool))
    (live : c.state.val<5) (delimiter : c.tape (tableHead,c.heads tableHead)=some false):
    texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadSkipTableMaterial tableHead) c=
      ⟨⟨c.state.val+1,by omega⟩,fun i=>c.heads i+((if i=tableHead then .right else .stay):Motion).offset,c.tape⟩ :=by
  apply texHierarchyOrdinaryEchoMoveStepMaterial
  simp [texHierarchyPhysicalPayloadSkipTableMaterial,texHierarchyOrdinaryScanMaterial,live,delimiter]

end TwoTapes.Physical.Preparation
