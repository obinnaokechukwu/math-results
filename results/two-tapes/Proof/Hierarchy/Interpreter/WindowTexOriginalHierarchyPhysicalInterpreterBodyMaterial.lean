module
public import WindowTexOriginalHierarchyPhysicalInterpreterReadSearchMaterial
public import WindowTexOriginalHierarchyPhysicalInterpreterApplyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalInstructionBodyPaidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) : Nat :=
  texHierarchyPhysicalInstructionReadSearchPaidMaterial T x+1+
    texHierarchyPhysicalInstructionApplyPaidMaterial (T x.state (texHierarchyOrdinaryScanMaterial x))

/-- The actual complete body of one fixed physical interpretation
cycle. The input is the concrete encoded original configuration.
The genuine table lookup, five scratch values, both physical work
writes, two physical moves and state update lead to actual
encoded original successor tapes and heads. The description is
still at its actual successful payload end, ready to restore. -/
theorem texHierarchyPhysicalInterpreterBodyMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c):
    let scan:=texHierarchyOrdinaryScanMaterial x
    let row:=original x.state scan
    let y:=texHierarchyOrdinaryStepMaterial original x
    let span:=texHierarchyPhysicalLabeledSearchOffsetMaterial (x.state.val,(scan 0).val,(scan 1).val)
      (texHierarchyLabeledTableRowsMaterial original)+texHierarchyUnaryFieldsLengthMaterial (texHierarchyTwoTapeInstructionFieldsMaterial row)
    let paid:=texHierarchyPhysicalInstructionBodyPaidMaterial original x
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionBodyTableMaterial) paid seed
    out.state=.inr (.inr (.inr (.inr (row.move 1,2)))) ∧
    out.heads 0=c.heads 0+Int.ofNat span ∧ (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 1 (out.heads 1) y.state.val ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 11 (out.heads 11) a ∧
    (∀ i : Fin 12,2≤i.val → i.val≤8 → out.tape (i,out.heads i-1)=none) ∧
    out.heads 9=texHierarchyPhysicalBlockAddressMaterial (base 0) a (y.heads 0) ∧
    out.heads 10=texHierarchyPhysicalBlockAddressMaterial (base 1) a (y.heads 1) ∧
    TexHierarchyPhysicalEncodedTapeMaterial (fun z=>out.tape (9,z)) (base 0) (fun z=>y.tape (0,z)) ∧
    TexHierarchyPhysicalEncodedTapeMaterial (fun z=>out.tape (10,z)) (base 1) (fun z=>y.tape (1,z)) ∧
    (∀ t<paid,∀ m,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionBodyTableMaterial) t seed).state≠.inr (.inr (.inr (.inr (m,2))))) :=by
  intro scan row y span paid seed out
  let T:=texHierarchyPhysicalInstructionReadSearchTableMaterial
  let U:=texHierarchyPhysicalInstructionApplyTableMaterial
  let readPaid:=texHierarchyPhysicalInstructionReadSearchPaidMaterial original x
  let applyPaid:=texHierarchyPhysicalInstructionApplyPaidMaterial row
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionReadSearchControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) readPaid rawSeed
  obtain ⟨done,head0,heads,echo,p0,p1,p2,p3,p4,scratch,first⟩:=
    texHierarchyPhysicalInterpreterReadSearchMaterial original base x c mode frame
  have early : ∀ t<readPaid,texHierarchyPhysicalInstructionBodyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state
    have absent : st≠.inr (.inr (.inr ())):=first t ht
    change texHierarchyPhysicalInstructionBodyGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr payload=>
        cases payload with
        | inl _=>rfl
        | inr payloadDone=>cases payloadDone;exact False.elim (absent eq)
  have hit : texHierarchyPhysicalInstructionBodyGateMaterial mid.state=some (.inl (.inl (0,0))):=by
    have state : mid.state=.inr (.inr (.inr ())):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHeads (i : Fin 12) (neq : i≠0) : next.heads i=c.heads i:=heads i neq
  have nextStateHome : next.tape (1,next.heads 1-1)=none:=by
    rw [nextHeads 1 (by decide)]
    exact (echo 1 (Or.inr (Or.inl rfl)) _).trans frame.state.2.2
  have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial next 11 (next.heads 11) a:=by
    rw [nextHeads 11 (by decide)]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 11 (Or.inr (Or.inr (by decide))) _).trans (frame.width.1 i hi)
    · exact (echo 11 (Or.inr (Or.inr (by decide))) _).trans frame.width.2.1
    · exact (echo 11 (Or.inr (Or.inr (by decide))) _).trans frame.width.2.2
  have next0 : TexHierarchyPhysicalUnaryOperandMaterial next 4 (next.heads 4) row.state.val:=by
    rw [nextHeads 4 (by decide)]
    exact p0
  have next1 : TexHierarchyPhysicalUnaryOperandMaterial next 5 (next.heads 5) (row.write 0).val:=by
    rw [nextHeads 5 (by decide)]
    exact p1
  have next2 : TexHierarchyPhysicalUnaryOperandMaterial next 6 (next.heads 6) (row.write 1).val:=by
    rw [nextHeads 6 (by decide)]
    exact p2
  have next3 : TexHierarchyPhysicalUnaryOperandMaterial next 7 (next.heads 7) (texActualOriginalMotionFinEquivMaterial (row.move 0)).val:=by
    rw [nextHeads 7 (by decide)]
    exact p3
  have next4 : TexHierarchyPhysicalUnaryOperandMaterial next 8 (next.heads 8) (texActualOriginalMotionFinEquivMaterial (row.move 1)).val:=by
    rw [nextHeads 8 (by decide)]
    exact p4
  obtain ⟨term,head9,head10,parked,stateChart,leftWrite,rightWrite,held,rightFirst⟩:=
    texHierarchyPhysicalInterpreterApplyMaterial row next rfl next0 next1 next2 next3 next4 nextWidth nextStateHome
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) applyPaid
    (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalWriteThreeRetagMaterial 0) next))
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInstructionBodyGateMaterial rawSeed readPaid applyPaid
      (.inl (.inl (0,0))) early hit
  have outHeads (i : Fin 12) (a : i≠9) (b : i≠10) : out.heads i=next.heads i:=by
    rw [actual];exact parked i a b
  have outEcho (i : Fin 12) (a : i≠1) (b : i≠9) (d : i≠10) (z : Int) : out.tape (i,z)=next.tape (i,z):=by
    rw [actual];exact held i a b d z
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · exact (outHeads 0 (by decide) (by decide)).trans head0
  · intro z;exact (outEcho 0 (by decide) (by decide) (by decide) z).trans (echo 0 (Or.inl rfl) z)
  · rw [outHeads 1 (by decide) (by decide),actual]
    exact stateChart
  · rw [outHeads 11 (by decide) (by decide)]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (outEcho 11 (by decide) (by decide) (by decide) _).trans (nextWidth.1 i hi)
    · exact (outEcho 11 (by decide) (by decide) (by decide) _).trans nextWidth.2.1
    · exact (outEcho 11 (by decide) (by decide) (by decide) _).trans nextWidth.2.2
  · intro i lo hi
    have a : i≠1:=by intro eq;subst i;omega
    have b : i≠9:=by intro eq;subst i;omega
    have d : i≠10:=by intro eq;subst i;omega
    rw [outHeads i b d,outEcho i a b d]
    exact scratch i lo hi
  · rw [actual]
    calc
      final.heads 9=next.heads 9+Int.ofNat a*(row.move 0).offset:=head9
      _=texHierarchyPhysicalBlockAddressMaterial (base 0) a (x.heads 0)+Int.ofNat a*(row.move 0).offset:=
        congrArg (fun h=>h+Int.ofNat a*(row.move 0).offset) ((nextHeads 9 (by decide)).trans frame.leftHead)
      _=texHierarchyPhysicalBlockAddressMaterial (base 0) a (y.heads 0):=texHierarchyPhysicalBlockAddressMotionMaterial (base 0) a (x.heads 0) (row.move 0)
  · rw [actual]
    calc
      final.heads 10=next.heads 10+Int.ofNat a*(row.move 1).offset:=head10
      _=texHierarchyPhysicalBlockAddressMaterial (base 1) a (x.heads 1)+Int.ofNat a*(row.move 1).offset:=
        congrArg (fun h=>h+Int.ofNat a*(row.move 1).offset) ((nextHeads 10 (by decide)).trans frame.rightHead)
      _=texHierarchyPhysicalBlockAddressMaterial (base 1) a (y.heads 1):=texHierarchyPhysicalBlockAddressMotionMaterial (base 1) a (x.heads 1) (row.move 1)
  · have home : next.heads 9=texHierarchyPhysicalBlockAddressMaterial (base 0) a (x.heads 0):=(nextHeads 9 (by decide)).trans frame.leftHead
    apply texHierarchyPhysicalEncodedTapeWriteMaterial (fun z=>c.tape (9,z)) (fun z=>out.tape (9,z)) (base 0) (x.heads 0)
      (fun z=>x.tape (0,z)) (row.write 0) frame.leftTape
    · intro i hi;rw [←home,actual];exact leftWrite.1 i hi
    · rw [←home,actual];exact leftWrite.2.1
    · intro z hz
      rw [←home] at hz
      rw [actual]
      exact (leftWrite.2.2 z hz).trans (echo 9 (Or.inr (Or.inr (by decide))) z)
  · have home : next.heads 10=texHierarchyPhysicalBlockAddressMaterial (base 1) a (x.heads 1):=(nextHeads 10 (by decide)).trans frame.rightHead
    apply texHierarchyPhysicalEncodedTapeWriteMaterial (fun z=>c.tape (10,z)) (fun z=>out.tape (10,z)) (base 1) (x.heads 1)
      (fun z=>x.tape (1,z)) (row.write 1) frame.rightTape
    · intro i hi;rw [←home,actual];exact rightWrite.1 i hi
    · rw [←home,actual];exact rightWrite.2.1
    · intro z hz
      rw [←home] at hz
      rw [actual]
      exact (rightWrite.2.2 z hz).trans (echo 10 (Or.inr (Or.inr (by decide))) z)
  · intro t ht m impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInstructionBodyGateMaterial rawSeed readPaid applyPaid
      (.inl (.inl (0,0))) early hit (fun st=>∃ d,st=.inr (.inr (.inr (d,2)))) (fun j hj h=>by
        obtain ⟨d,eq⟩:=h
        exact rightFirst j hj d eq) t ht) ⟨.inr (.inr (.inr (m,2))),impossible,m,rfl⟩

end TwoTapes.Physical.Preparation
