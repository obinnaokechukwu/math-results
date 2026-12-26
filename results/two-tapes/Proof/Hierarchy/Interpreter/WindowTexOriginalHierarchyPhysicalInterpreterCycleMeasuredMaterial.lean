module
public import WindowTexOriginalHierarchyPhysicalInterpreterBodyMaterial
public import WindowTexOriginalHierarchyPhysicalSearchOffsetBoundMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalInstructionCyclePaidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) : Nat :=
  let scan:=texHierarchyOrdinaryScanMaterial x
  let row:=T x.state scan
  let span:=texHierarchyPhysicalLabeledSearchOffsetMaterial (x.state.val,(scan 0).val,(scan 1).val)
    (texHierarchyLabeledTableRowsMaterial T)+texHierarchyUnaryFieldsLengthMaterial (texHierarchyTwoTapeInstructionFieldsMaterial row)
  texHierarchyPhysicalInstructionBodyPaidMaterial T x+1+(span+2)

theorem texHierarchyPhysicalInterpreterCycleMeasuredMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c):
    let y:=texHierarchyOrdinaryStepMaterial original x
    let paid:=texHierarchyPhysicalInstructionCyclePaidMaterial original x
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) paid seed
    out.state=.inr 2 ∧ TexHierarchyPhysicalInterpreterFrameMaterial original base y out ∧
    out.heads 0=c.heads 0 ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) t seed).state≠.inr 2) :=by
  intro y paid seed out
  let scan:=texHierarchyOrdinaryScanMaterial x
  let row:=original x.state scan
  let key:=(x.state.val,(scan 0).val,(scan 1).val)
  let rows:=texHierarchyLabeledTableRowsMaterial original
  let span:=texHierarchyPhysicalLabeledSearchOffsetMaterial key rows+texHierarchyUnaryFieldsLengthMaterial (texHierarchyTwoTapeInstructionFieldsMaterial row)
  let T:=texHierarchyPhysicalInstructionBodyTableMaterial
  let U:=texHierarchyPhysicalDescriptionHomeTableMaterial (0:Fin 12)
  let bodyPaid:=texHierarchyPhysicalInstructionBodyPaidMaterial original x
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionBodyControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) bodyPaid rawSeed
  obtain ⟨done,head0,echo0,state,width,scratch,head9,head10,leftTape,rightTape,first⟩:=
    texHierarchyPhysicalInterpreterBodyMaterial original base x c mode frame
  have early : ∀ t<bodyPaid,texHierarchyPhysicalInstructionHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state
    have absent : ∀ m,st≠.inr (.inr (.inr (.inr (m,2)))):=first t ht
    change texHierarchyPhysicalInstructionHomeGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr rest=>
        cases rest with
        | inl _=>rfl
        | inr rest=>
          cases rest with
          | inl _=>rfl
          | inr pair=>
            rcases pair with ⟨m,j⟩
            have neq : j≠2:=by intro same;exact absent m (by rw [eq,same])
            simp [texHierarchyPhysicalInstructionHomeGateMaterial,neq]
  have hit : texHierarchyPhysicalInstructionHomeGateMaterial mid.state=some 0:=by
    have stateEq : mid.state=.inr (.inr (.inr (.inr (row.move 1,2)))):=done
    rw [stateEq]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have lookup : texHierarchyLabeledLookupMaterial key rows=some (texHierarchyTwoTapeInstructionFieldsMaterial row):=
    texHierarchyLabeledTableLookupFieldsMaterial original x.state scan
  have bound : span≤texHierarchyUnaryFieldsLengthMaterial (texHierarchyLabeledRowsFieldsMaterial rows):=
    texHierarchyPhysicalSearchOffsetBoundMaterial key rows _ lookup
  have loaded : ∀ i<span,next.tape (0,c.heads 0+Int.ofNat i)≠none:=by
    intro i hi
    have tape : next.tape (0,c.heads 0+Int.ofNat i)=c.tape (0,c.heads 0+Int.ofNat i):=echo0 _
    rw [tape]
    exact texHierarchyUnaryFieldsNonblankMaterial _ _ _ frame.description i (Nat.lt_of_lt_of_le hi bound)
  have home : next.tape (0,c.heads 0-1)=none:=(echo0 _).trans frame.descriptionHome
  obtain ⟨term,descriptionHead,parked,held,rightFirst⟩:=texHierarchyPhysicalDescriptionHomeMaterial (0:Fin 12) span (c.heads 0)
    next rfl head0 loaded home
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (span+2) next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInstructionHomeGateMaterial rawSeed bodyPaid (span+2) 0 early hit
  have finalHead : out.heads 0=c.heads 0:=by rw [actual];exact descriptionHead
  have parkedFinal (i : Fin 12) (hi : i≠0) : out.heads i=next.heads i:=by rw [actual];exact parked i hi
  have finalTape : out.tape=next.tape:=by rw [actual];exact held
  have tableEcho : (fun z=>out.tape (0,z))=(fun z=>c.tape (0,z)):=by funext z;rw [finalTape];exact echo0 z
  have reached : TexHierarchyPhysicalInterpreterFrameMaterial original base y out:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [tableEcho,finalHead]
      exact frame.description
    · rw [finalHead,finalTape];exact home
    · rw [parkedFinal 1 (by decide)]
      unfold TexHierarchyPhysicalUnaryOperandMaterial at state ⊢
      rw [finalTape];exact state
    · rw [parkedFinal 11 (by decide)]
      unfold TexHierarchyPhysicalUnaryOperandMaterial at width ⊢
      rw [finalTape];exact width
    · intro i lo hi
      have neq : i≠0:=by intro eq;subst i;omega
      rw [parkedFinal i neq,finalTape]
      exact scratch i lo hi
    · exact (parkedFinal 9 (by decide)).trans head9
    · exact (parkedFinal 10 (by decide)).trans head10
    · rw [finalTape];exact leftTape
    · rw [finalTape];exact rightTape
  refine ⟨?_,reached,finalHead,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInstructionHomeGateMaterial rawSeed bodyPaid (span+2) 0 early hit
      (fun st=>st=2) (fun j hj=>rightFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
