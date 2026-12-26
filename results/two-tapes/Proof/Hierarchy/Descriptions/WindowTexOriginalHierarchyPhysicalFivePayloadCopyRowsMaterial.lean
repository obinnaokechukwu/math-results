module
public import WindowTexOriginalHierarchyPhysicalPayloadCopyHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

abbrev TexHierarchyPhysicalFivePayloadCopyControlMaterial := (Fin 5×(Fin 3⊕Fin 4))⊕Unit

def texHierarchyPhysicalPayloadScratchMaterial (j : Fin 5) : Fin 9 :=
  ⟨j.val+4,by have b:=j.isLt;omega⟩

def texHierarchyPhysicalFivePayloadCopyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 9 TexHierarchyPhysicalFivePayloadCopyControlMaterial (Option Bool) :=
  fun st xs=>match st with
    | .inr _=>⟨.inr (),xs,fun _=>.stay⟩
    | .inl (j,q)=>
      match q with
      | .inr done=>
        if done=2 then
          if h:j.val+1<5 then ⟨.inl (⟨j.val+1,h⟩,.inl 0),xs,fun _=>.stay⟩
          else ⟨.inr (),xs,fun _=>.stay⟩
        else
          let row:=texHierarchyPhysicalPayloadCopyHomeTableMaterial (0:Fin 9) (texHierarchyPhysicalPayloadScratchMaterial j) q xs
          ⟨.inl (j,row.state),row.write,row.move⟩
      | .inl _=>
        let row:=texHierarchyPhysicalPayloadCopyHomeTableMaterial (0:Fin 9) (texHierarchyPhysicalPayloadScratchMaterial j) q xs
        ⟨.inl (j,row.state),row.write,row.move⟩

def texHierarchyPhysicalFivePayloadRetagMaterial (j : Fin 5) (q : Fin 3⊕Fin 4):TexHierarchyPhysicalFivePayloadCopyControlMaterial :=
  .inl (j,q)

def texHierarchyPhysicalFivePayloadNextMaterial (j : Fin 5) : TexHierarchyPhysicalFivePayloadCopyControlMaterial :=
  if h:j.val+1<5 then .inl (⟨j.val+1,h⟩,.inl 0) else .inr ()

theorem texHierarchyPhysicalFivePayloadLiveMaterial (j : Fin 5)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3⊕Fin 4) (Option Bool))
    (live : c.state≠.inr 2) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial
      (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j) c)=
    texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j)
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadCopyHomeTableMaterial 0 (texHierarchyPhysicalPayloadScratchMaterial j)) c):=by
  cases state : c.state with
  | inl q=>
    unfold texHierarchyOrdinaryStepMaterial
    simp only [texHierarchyOrdinaryRetagMaterial,texHierarchyPhysicalFivePayloadCopyTableMaterial,
      texHierarchyPhysicalFivePayloadRetagMaterial,state]
    rfl
  | inr q=>
    have neq : q≠2:=by intro same;exact live (by rw [state,same])
    unfold texHierarchyOrdinaryStepMaterial
    simp only [texHierarchyOrdinaryRetagMaterial,texHierarchyPhysicalFivePayloadCopyTableMaterial,
      texHierarchyPhysicalFivePayloadRetagMaterial,state,ite_eq_right neq]
    rfl

theorem texHierarchyPhysicalFivePayloadTerminalMaterial (j : Fin 5)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3⊕Fin 4) (Option Bool))
    (done : c.state=.inr 2) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial
      (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j) c)=
    ⟨texHierarchyPhysicalFivePayloadNextMaterial j,c.heads,c.tape⟩:=by
  let input:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j) c
  have actual : texHierarchyPhysicalFivePayloadCopyTableMaterial input.state (texHierarchyOrdinaryScanMaterial input)=
      ⟨texHierarchyPhysicalFivePayloadNextMaterial j,texHierarchyOrdinaryScanMaterial input,fun _=>.stay⟩:=by
    change texHierarchyPhysicalFivePayloadCopyTableMaterial (.inl (j,c.state)) _=_
    rw [done]
    by_cases h : j.val+1<5 <;> simp [texHierarchyPhysicalFivePayloadCopyTableMaterial,texHierarchyPhysicalFivePayloadNextMaterial,h]
  have step:=texHierarchyOrdinaryEchoMoveStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial input
    (texHierarchyPhysicalFivePayloadNextMaterial j) _ actual
  rw [step]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyPhysicalFivePayloadPrefixMaterial (j : Fin 5)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3⊕Fin 4) (Option Bool)) (t : Nat)
    (first : ∀ i<t,(texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadCopyHomeTableMaterial 0 (texHierarchyPhysicalPayloadScratchMaterial j))) i c).state≠.inr 2) :
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial) t
      (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j) c)=
    texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j)
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalPayloadCopyHomeTableMaterial 0 (texHierarchyPhysicalPayloadScratchMaterial j))) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalPayloadCopyHomeTableMaterial (0:Fin 9) (texHierarchyPhysicalPayloadScratchMaterial j)
    let next:=texHierarchyOrdinaryStepMaterial T c
    have live : c.state≠.inr 2:=first 0 (Nat.zero_lt_succ _)
    have rest : ∀ i<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i next).state≠.inr 2:=
      fun i hi=>first (i+1) (Nat.succ_lt_succ hi)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFivePayloadCopyTableMaterial
        (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial j) c))=_
    rw [texHierarchyPhysicalFivePayloadLiveMaterial j c live]
    exact ih next rest

end TwoTapes.Physical.Preparation
