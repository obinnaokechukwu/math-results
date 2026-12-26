module
public import WindowTexOriginalHierarchyPhysicalBlockCopyLiftedMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

abbrev TexHierarchyPhysicalWriteThreeControlMaterial := (Fin 3×Fin 4)⊕Unit

def texHierarchyPhysicalWriteSourceMaterial (j : Fin 3) : Fin 12 :=
  ⟨j.val+4,by have b:=j.isLt;omega⟩

def texHierarchyPhysicalWriteTargetMaterial (j : Fin 3) : Fin 12 :=
  if j=0 then 1 else if j=1 then 9 else 10

def texHierarchyPhysicalWriteLocalTableMaterial (j : Fin 3) :
    TexHierarchyOrdinaryTableMaterial 12 (Fin 4) (Option Bool) :=
  texHierarchyTwoHeadLiftTableMaterial (texHierarchyPhysicalWriteSourceMaterial j)
    (texHierarchyPhysicalWriteTargetMaterial j) (texHierarchyPhysicalBlockCopyTableMaterial 0)

def texHierarchyPhysicalWriteThreeTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalWriteThreeControlMaterial (Option Bool) :=
  fun st xs=>match st with
    | .inr _=>⟨.inr (),xs,fun _=>.stay⟩
    | .inl (j,q)=>
      if q=2 then
        if h:j.val+1<3 then ⟨.inl (⟨j.val+1,h⟩,0),xs,fun _=>.stay⟩
        else ⟨.inr (),xs,fun _=>.stay⟩
      else
        let row:=texHierarchyPhysicalWriteLocalTableMaterial j q xs
        ⟨.inl (j,row.state),row.write,row.move⟩

def texHierarchyPhysicalWriteThreeRetagMaterial (j : Fin 3) (q : Fin 4):TexHierarchyPhysicalWriteThreeControlMaterial :=
  .inl (j,q)

def texHierarchyPhysicalWriteThreeNextMaterial (j : Fin 3) : TexHierarchyPhysicalWriteThreeControlMaterial :=
  if h:j.val+1<3 then .inl (⟨j.val+1,h⟩,0) else .inr ()

theorem texHierarchyPhysicalWriteThreeLiveMaterial (j : Fin 3)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool))
    (live : c.state≠2) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial
      (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j) c)=
    texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j)
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalWriteLocalTableMaterial j) c):=by
  unfold texHierarchyOrdinaryStepMaterial
  simp only [texHierarchyOrdinaryRetagMaterial,texHierarchyPhysicalWriteThreeTableMaterial,
    texHierarchyPhysicalWriteThreeRetagMaterial,ite_eq_right live]
  rfl

theorem texHierarchyPhysicalWriteThreeTerminalMaterial (j : Fin 3)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool))
    (done : c.state=2) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial
      (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j) c)=
    ⟨texHierarchyPhysicalWriteThreeNextMaterial j,c.heads,c.tape⟩:=by
  let input:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j) c
  have actual : texHierarchyPhysicalWriteThreeTableMaterial input.state (texHierarchyOrdinaryScanMaterial input)=
      ⟨texHierarchyPhysicalWriteThreeNextMaterial j,texHierarchyOrdinaryScanMaterial input,fun _=>.stay⟩:=by
    change texHierarchyPhysicalWriteThreeTableMaterial (.inl (j,c.state)) _=_
    rw [done]
    by_cases h : j.val+1<3 <;> simp [texHierarchyPhysicalWriteThreeTableMaterial,texHierarchyPhysicalWriteThreeNextMaterial,h]
  have step:=texHierarchyOrdinaryEchoMoveStepMaterial texHierarchyPhysicalWriteThreeTableMaterial input
    (texHierarchyPhysicalWriteThreeNextMaterial j) _ actual
  rw [step]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyPhysicalWriteThreePrefixMaterial (j : Fin 3)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (t : Nat)
    (first : ∀ i<t,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalWriteLocalTableMaterial j)) i c).state≠2) :
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial) t
      (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j) c)=
    texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j)
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalWriteLocalTableMaterial j)) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalWriteLocalTableMaterial j
    let next:=texHierarchyOrdinaryStepMaterial T c
    have live : c.state≠2:=first 0 (Nat.zero_lt_succ _)
    have rest : ∀ i<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i next).state≠2:=
      fun i hi=>first (i+1) (Nat.succ_lt_succ hi)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalWriteThreeTableMaterial
        (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial j) c))=_
    rw [texHierarchyPhysicalWriteThreeLiveMaterial j c live]
    exact ih next rest

end TwoTapes.Physical.Preparation
