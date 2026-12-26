module
public import WindowTexOriginalHierarchyPhysicalInterpreterFrameMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalInstructionMovePaidMaterial (a : Nat) (m0 m1 : TwoTapes.StagedDecoder.Motion) : Nat :=
  (texHierarchyPhysicalMotionDecodePaidMaterial m0+1+(2*a+2))+1+(texHierarchyPhysicalMotionDecodePaidMaterial m1+1+(2*a+2))

def texHierarchyPhysicalInstructionApplyPaidMaterial {q a : Nat}
    (row : TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a)) : Nat :=
  (2*row.state.val+2+1)+(2*(row.write 0).val+2+1)+(2*(row.write 1).val+2+1)+1+
    texHierarchyPhysicalInstructionMovePaidMaterial a (row.move 0) (row.move 1)

/-- Apply the five actually copied original table-row fields
on the same fixed physical instruction bank. The three proper
writes and the two true neighboring block moves are composed
at their actual paid cut. No second arbitrary next state or
future input is supplied. The output is exactly the actual
new state and the two changed working block prefixes. -/
theorem texHierarchyPhysicalInterpreterApplyMaterial {q a : Nat}
    (row : TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (field0 : TexHierarchyPhysicalUnaryOperandMaterial c 4 (c.heads 4) row.state.val)
    (field1 : TexHierarchyPhysicalUnaryOperandMaterial c 5 (c.heads 5) (row.write 0).val)
    (field2 : TexHierarchyPhysicalUnaryOperandMaterial c 6 (c.heads 6) (row.write 1).val)
    (field3 : TexHierarchyPhysicalUnaryOperandMaterial c 7 (c.heads 7) (texActualOriginalMotionFinEquivMaterial (row.move 0)).val)
    (field4 : TexHierarchyPhysicalUnaryOperandMaterial c 8 (c.heads 8) (texActualOriginalMotionFinEquivMaterial (row.move 1)).val)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 11 (c.heads 11) a)
    (stateHome : c.tape (1,c.heads 1-1)=none) :
    let paid:=texHierarchyPhysicalInstructionApplyPaidMaterial row
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 0) c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionApplyTableMaterial) paid seed
    out.state=.inr (.inr (.inr (row.move 1,2))) ∧
    out.heads 9=c.heads 9+Int.ofNat a*(row.move 0).offset ∧
    out.heads 10=c.heads 10+Int.ofNat a*(row.move 1).offset ∧
    (∀ i,i≠9 → i≠10 → out.heads i=c.heads i) ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 1 (c.heads 1) row.state.val ∧
    ((∀ i<(row.write 0).val,out.tape (9,c.heads 9+Int.ofNat i)=some true) ∧
      out.tape (9,c.heads 9+Int.ofNat (row.write 0).val)=some false ∧
      ∀ z,z<c.heads 9∨c.heads 9+Int.ofNat (row.write 0).val<z → out.tape (9,z)=c.tape (9,z)) ∧
    ((∀ i<(row.write 1).val,out.tape (10,c.heads 10+Int.ofNat i)=some true) ∧
      out.tape (10,c.heads 10+Int.ofNat (row.write 1).val)=some false ∧
      ∀ z,z<c.heads 10∨c.heads 10+Int.ofNat (row.write 1).val<z → out.tape (10,z)=c.tape (10,z)) ∧
    (∀ i,i≠1 → i≠9 → i≠10 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,∀ m,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionApplyTableMaterial)
      t seed).state≠.inr (.inr (.inr (m,2)))) :=by
  intro paid seed out
  let T:=texHierarchyPhysicalWriteThreeTableMaterial
  let U:=texHierarchyPhysicalMoveTwoWorkHeadsTableMaterial
  let writePaid:=(2*row.state.val+2+1)+(2*(row.write 0).val+2+1)+(2*(row.write 1).val+2+1)
  let movePaid:=texHierarchyPhysicalInstructionMovePaidMaterial a (row.move 0) (row.move 1)
  let rawSeed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 0) c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) writePaid rawSeed
  obtain ⟨done,heads,stateWrite,leftWrite,rightWrite,echo,first⟩:=texHierarchyPhysicalWriteThreeWholeMaterial
    row.state.val (row.write 0).val (row.write 1).val c mode field0 field1 field2
  have early : ∀ t<writePaid,texHierarchyPhysicalInstructionApplyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state
    have absent : st≠.inr ():=first t ht
    change texHierarchyPhysicalInstructionApplyGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr u=>cases u;exact False.elim (absent eq)
  have hit : texHierarchyPhysicalInstructionApplyGateMaterial mid.state=some (.inl (.inl (.inl 0))):=by
    have state : mid.state=.inr ():=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool):=⟨.inl 0,mid.heads,mid.tape⟩
  have nextHeads : next.heads=c.heads:=heads
  have nextField3 : TexHierarchyPhysicalUnaryOperandMaterial next 7 (next.heads 7) (texActualOriginalMotionFinEquivMaterial (row.move 0)).val:=by
    rw [nextHeads]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 7 (by decide) (by decide) (by decide) _).trans (field3.1 i hi)
    · exact (echo 7 (by decide) (by decide) (by decide) _).trans field3.2.1
    · exact (echo 7 (by decide) (by decide) (by decide) _).trans field3.2.2
  have nextField4 : TexHierarchyPhysicalUnaryOperandMaterial next 8 (next.heads 8) (texActualOriginalMotionFinEquivMaterial (row.move 1)).val:=by
    rw [nextHeads]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 8 (by decide) (by decide) (by decide) _).trans (field4.1 i hi)
    · exact (echo 8 (by decide) (by decide) (by decide) _).trans field4.2.1
    · exact (echo 8 (by decide) (by decide) (by decide) _).trans field4.2.2
  have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial next 11 (next.heads 11) a:=by
    rw [nextHeads]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 11 (by decide) (by decide) (by decide) _).trans (width.1 i hi)
    · exact (echo 11 (by decide) (by decide) (by decide) _).trans width.2.1
    · exact (echo 11 (by decide) (by decide) (by decide) _).trans width.2.2
  obtain ⟨term,head9,head10,parked,held,rightFirst⟩:=texHierarchyPhysicalMoveTwoWorkHeadsMaterial a (row.move 0) (row.move 1)
    next rfl nextField3 nextField4 nextWidth
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) movePaid
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInstructionApplyGateMaterial rawSeed writePaid movePaid
      (.inl (.inl (.inl 0))) early hit
  have tape : out.tape=mid.tape:=by rw [actual];exact held
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact head9.trans (congrArg (fun h=>h+Int.ofNat a*(row.move 0).offset) (congrFun nextHeads 9))
  · rw [actual];exact head10.trans (congrArg (fun h=>h+Int.ofNat a*(row.move 1).offset) (congrFun nextHeads 10))
  · intro i a b;rw [actual];exact (parked i a b).trans (congrFun nextHeads i)
  · refine ⟨?_,?_,?_⟩
    · intro i hi;rw [tape];exact stateWrite.1 i hi
    · rw [tape];exact stateWrite.2.1
    · rw [tape]
      exact (stateWrite.2.2 _ (Or.inl (by omega))).trans stateHome
  · rw [tape];exact leftWrite
  · rw [tape];exact rightWrite
  · intro i a b d z;rw [tape];exact echo i a b d z
  · intro t ht m impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInstructionApplyGateMaterial rawSeed writePaid movePaid
      (.inl (.inl (.inl 0))) early hit (fun st=>∃ d,st=.inr (.inr (d,2))) (fun j hj h=>by
        obtain ⟨d,eq⟩:=h
        exact rightFirst j hj d eq) t ht) ⟨.inr (.inr (m,2)),impossible,m,rfl⟩

end TwoTapes.Physical.Preparation
