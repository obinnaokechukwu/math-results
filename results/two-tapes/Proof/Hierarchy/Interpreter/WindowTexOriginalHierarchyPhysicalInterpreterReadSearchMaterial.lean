module
public import WindowTexOriginalHierarchyPhysicalInterpreterFrameMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalInstructionPayloadPaidMaterial {q a : Nat}
    (row : TexHierarchyOrdinaryInstructionMaterial 2 (Fin q) (Fin a)) : Nat :=
  2*row.state.val+5+(2*(row.write 0).val+5)+(2*(row.write 1).val+5)+
  (2*(texActualOriginalMotionFinEquivMaterial (row.move 0)).val+5)+
  (2*(texActualOriginalMotionFinEquivMaterial (row.move 1)).val+5)

def texHierarchyPhysicalInstructionSearchPaidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2→Fin a) : Nat :=
  texHierarchyPhysicalLabeledSearchPaidMaterial (state.val,(scan 0).val,(scan 1).val) (texHierarchyLabeledTableRowsMaterial T)+1+
    texHierarchyPhysicalInstructionPayloadPaidMaterial (T state scan)

def texHierarchyPhysicalInstructionReadSearchPaidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) : Nat :=
  (2*(texHierarchyOrdinaryScanMaterial x 0).val+2)+1+(2*(texHierarchyOrdinaryScanMaterial x 1).val+2)+1+
    texHierarchyPhysicalInstructionSearchPaidMaterial T x.state (texHierarchyOrdinaryScanMaterial x)

/-- One actual original state plus two actual scanned working
blocks determine the genuine next instruction by physical
sequential table search. All five payload fields are written
into their own actual scratch counters on the same fixed
twelve-tape table. The original working tapes/state and width
are still unchanged, and the successful payload cut is first. -/
theorem texHierarchyPhysicalInterpreterReadSearchMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c):
    let scan:=texHierarchyOrdinaryScanMaterial x
    let row:=original x.state scan
    let key:=(x.state.val,(scan 0).val,(scan 1).val)
    let rows:=texHierarchyLabeledTableRowsMaterial original
    let paid:=texHierarchyPhysicalInstructionReadSearchPaidMaterial original x
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionReadSearchTableMaterial) paid seed
    out.state=.inr (.inr (.inr ())) ∧
    out.heads 0=c.heads 0+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key rows+
      texHierarchyUnaryFieldsLengthMaterial (texHierarchyTwoTapeInstructionFieldsMaterial row)) ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧
    (∀ i : Fin 12,i=0∨i=1∨9≤i.val → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 4 (c.heads 4) row.state.val ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 5 (c.heads 5) (row.write 0).val ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 6 (c.heads 6) (row.write 1).val ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 7 (c.heads 7) (texActualOriginalMotionFinEquivMaterial (row.move 0)).val ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 8 (c.heads 8) (texActualOriginalMotionFinEquivMaterial (row.move 1)).val ∧
    (∀ i : Fin 12,2≤i.val → i.val≤8 → out.tape (i,out.heads i-1)=none) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionReadSearchTableMaterial) t seed).state≠.inr (.inr (.inr ()))) :=by
  intro scan row key rows paid seed out
  let m0:=(scan 0).val
  let m1:=(scan 1).val
  let readPaid:=(2*m0+2)+1+(2*m1+2)
  let searchPaid:=texHierarchyPhysicalInstructionSearchPaidMaterial original x.state scan
  let T:=texHierarchyPhysicalReadTwoWorkKeysTableMaterial
  let U:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=3) texHierarchyPhysicalSearchAndFivePayloadTableMaterial
  let rawSeed : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) readPaid rawSeed
  have left : TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>c.tape (9,z)) (c.heads 9) m0:=by
    rw [frame.leftHead]
    exact frame.leftTape (x.heads 0)
  have right : TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>c.tape (10,z)) (c.heads 10) m1:=by
    rw [frame.rightHead]
    exact frame.rightTape (x.heads 1)
  obtain ⟨done,heads,key0,key1,echo,first⟩:=texHierarchyPhysicalReadTwoWorkKeysMaterial m0 m1 c mode
    left.1 left.2 right.1 right.2 (frame.scratchHome 2 (by decide) (by decide)) (frame.scratchHome 3 (by decide) (by decide))
  have early : ∀ t<readPaid,texHierarchyPhysicalInstructionReadSearchGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t rawSeed).state
    have absent : st≠.inr 2:=first t ht
    change texHierarchyPhysicalInstructionReadSearchGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalInstructionReadSearchGateMaterial,neq]
  have hit : texHierarchyPhysicalInstructionReadSearchGateMaterial mid.state=some (.inl (.inl (.inl (true,.inl 0)))):=by
    have state : mid.state=.inr 2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool):=⟨(true,.inl 0),mid.heads,mid.tape⟩
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=9) (r:=3) next
  have nextHeads : next.heads=c.heads:=heads
  have description : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>small.tape (0,z)) (small.heads 0)
      (texHierarchyLabeledRowsFieldsMaterial rows):=by
    change TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>next.tape (0,z)) (next.heads 0) _
    have eq : (fun z=>next.tape (0,z))=(fun z=>c.tape (0,z)):=funext (echo 0 (by decide) (by decide))
    rw [nextHeads,eq]
    exact frame.description
  have stateChart : TexHierarchyPhysicalUnaryOperandMaterial small 1 (small.heads 1) x.state.val:=by
    have head : small.heads 1=c.heads 1:=congrFun nextHeads 1
    rw [head]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 1 (by decide) (by decide) _).trans (frame.state.1 i hi)
    · exact (echo 1 (by decide) (by decide) _).trans frame.state.2.1
    · exact (echo 1 (by decide) (by decide) _).trans frame.state.2.2
  have chart0 : TexHierarchyPhysicalUnaryOperandMaterial small 2 (small.heads 2) m0:=by
    have head : small.heads 2=c.heads 2:=congrFun nextHeads 2
    rw [head]
    exact key0
  have chart1 : TexHierarchyPhysicalUnaryOperandMaterial small 3 (small.heads 3) m1:=by
    have head : small.heads 3=c.heads 3:=congrFun nextHeads 3
    rw [head]
    exact key1
  have homes : ∀ j : Fin 5,small.tape (texHierarchyPhysicalPayloadScratchMaterial j,small.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=by
    intro j
    let i:=Fin.castAdd 3 (texHierarchyPhysicalPayloadScratchMaterial j)
    have v : i.val=j.val+4:=rfl
    have not2 : i≠2:=by intro eq;have h:=congrArg Fin.val eq;change i.val=2 at h;omega
    have not3 : i≠3:=by intro eq;have h:=congrArg Fin.val eq;change i.val=3 at h;omega
    have h : small.heads (texHierarchyPhysicalPayloadScratchMaterial j)=c.heads i:=congrFun nextHeads i
    rw [h]
    exact (echo i not2 not3 _).trans (frame.scratchHome i (by omega) (by have b:=j.isLt;omega))
  have physical:=texHierarchyPhysicalSearchAndFivePayloadMaterial original x.state scan small rfl description
    stateChart.1 stateChart.2.1 stateChart.2.2 chart0.1 chart0.2.1 chart0.2.2 chart1.1 chart1.2.1 chart1.2.2 homes
  have fence:=texHierarchyPhysicalSearchAndFivePayloadFenceMaterial original x.state scan small rfl description
    stateChart.1 stateChart.2.1 stateChart.2.2 chart0.1 chart0.2.1 chart0.2.2 chart1.1 chart1.2.1 chart1.2.2 homes
  let rightSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionSearchControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next))
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) searchPaid rightSeed
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 9 TexHierarchyPhysicalInstructionSearchControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl small))
  have localSeed : texHierarchyPhysicalPrefixProjectMaterial (p:=9) (r:=3) rightSeed=smallSeed:=rfl
  have paidEq : searchPaid=texHierarchyPhysicalLabeledSearchPaidMaterial key rows+1+
      ((row.state.val+1+1+(row.state.val+2)+1)+((row.write 0).val+1+1+((row.write 0).val+2)+1)+
      ((row.write 1).val+1+1+((row.write 1).val+2)+1)+
      ((texActualOriginalMotionFinEquivMaterial (row.move 0)).val+1+1+((texActualOriginalMotionFinEquivMaterial (row.move 0)).val+2)+1)+
      ((texActualOriginalMotionFinEquivMaterial (row.move 1)).val+1+1+((texActualOriginalMotionFinEquivMaterial (row.move 1)).val+2)+1)):=by
    dsimp [searchPaid,texHierarchyPhysicalInstructionSearchPaidMaterial,texHierarchyPhysicalInstructionPayloadPaidMaterial,key,rows,row]
    omega
  let smallPaid:=texHierarchyPhysicalLabeledSearchPaidMaterial key rows+1+
      ((row.state.val+1+1+(row.state.val+2)+1)+((row.write 0).val+1+1+((row.write 0).val+2)+1)+
      ((row.write 1).val+1+1+((row.write 1).val+2)+1)+
      ((texActualOriginalMotionFinEquivMaterial (row.move 0)).val+1+1+((texActualOriginalMotionFinEquivMaterial (row.move 0)).val+2)+1)+
      ((texActualOriginalMotionFinEquivMaterial (row.move 1)).val+1+1+((texActualOriginalMotionFinEquivMaterial (row.move 1)).val+2)+1))
  let looked:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalSearchAndFivePayloadTableMaterial) smallPaid smallSeed
  obtain ⟨rawProjection,outerHeads,outerTape⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=3) texHierarchyPhysicalSearchAndFivePayloadTableMaterial rightSeed searchPaid
  have projection : texHierarchyPhysicalPrefixProjectMaterial (p:=9) (r:=3) final=looked:=by
    calc
      _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalSearchAndFivePayloadTableMaterial) searchPaid
        (texHierarchyPhysicalPrefixProjectMaterial (p:=9) (r:=3) rightSeed):=rawProjection
      _=looked:=by
        unfold looked
        rw [localSeed]
        have date : searchPaid=smallPaid:=paidEq
        rw [date]
  have atHead (j : Fin 9) : final.heads (Fin.castAdd 3 j)=looked.heads j:=congrArg (fun y=>y.heads j) projection
  have atTape (j : Fin 9) (z : Int) : final.tape (Fin.castAdd 3 j,z)=looked.tape (j,z):=congrArg (fun y=>y.tape (j,z)) projection
  have atState : final.state=looked.state:=congrArg (fun y=>y.state) projection
  obtain ⟨term,kept,held,p0,p1,p2,p3,p4⟩:=physical
  obtain ⟨endHead,rightFirst⟩:=fence
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInstructionReadSearchGateMaterial rawSeed readPaid searchPaid
      (.inl (.inl (.inl (true,.inl 0)))) early hit
  have finalHeads (i : Fin 12) (not0 : i≠0) : final.heads i=c.heads i:=by
    by_cases within : i.val<9
    · let j : Fin 9:=i.castLT within
      have same : Fin.castAdd 3 j=i:=Fin.ext rfl
      have notj : j≠0:=by intro eq;apply not0;rw [←same,eq];rfl
      rw [←same]
      exact (atHead j).trans ((kept j notj).trans (congrFun nextHeads _))
    · exact (outerHeads i (Nat.le_of_not_gt within)).trans (congrFun nextHeads i)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr (atState.trans term)
  · rw [actual]
    have source : small.heads 0=c.heads 0:=congrFun nextHeads 0
    exact ((atHead 0).trans endHead).trans (congrArg (fun h=>h+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key rows+
      texHierarchyUnaryFieldsLengthMaterial (texHierarchyTwoTapeInstructionFieldsMaterial row))) source)
  · intro i hi;rw [actual];exact finalHeads i hi
  · intro i selected z
    rw [actual]
    rcases selected with eq|eq|outer
    · subst i;exact (atTape 0 z).trans ((held 0 (by decide) z).trans (echo 0 (by decide) (by decide) z))
    · subst i;exact (atTape 1 z).trans ((held 1 (by decide) z).trans (echo 1 (by decide) (by decide) z))
    · have neq2 : i≠2:=by intro eq;subst i;omega
      have neq3 : i≠3:=by intro eq;subst i;omega
      exact (outerTape i outer z).trans (echo i neq2 neq3 z)
  · have baseHead : small.heads (texHierarchyPhysicalPayloadScratchMaterial 0)=c.heads 4:=congrFun nextHeads 4
    rw [actual]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 0) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 0)+Int.ofNat j)).trans (p0.1 j hj)
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 0) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 0)+Int.ofNat row.state.val)).trans p0.2.1
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 0) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 0)-1)).trans p0.2.2
  · have baseHead : small.heads (texHierarchyPhysicalPayloadScratchMaterial 1)=c.heads 5:=congrFun nextHeads 5
    rw [actual]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 1) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 1)+Int.ofNat j)).trans (p1.1 j hj)
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 1) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 1)+Int.ofNat (row.write 0).val)).trans p1.2.1
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 1) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 1)-1)).trans p1.2.2
  · have baseHead : small.heads (texHierarchyPhysicalPayloadScratchMaterial 2)=c.heads 6:=congrFun nextHeads 6
    rw [actual]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 2) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 2)+Int.ofNat j)).trans (p2.1 j hj)
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 2) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 2)+Int.ofNat (row.write 1).val)).trans p2.2.1
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 2) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 2)-1)).trans p2.2.2
  · have baseHead : small.heads (texHierarchyPhysicalPayloadScratchMaterial 3)=c.heads 7:=congrFun nextHeads 7
    rw [actual]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 3) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 3)+Int.ofNat j)).trans (p3.1 j hj)
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 3) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 3)+Int.ofNat (texActualOriginalMotionFinEquivMaterial (row.move 0)).val)).trans p3.2.1
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 3) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 3)-1)).trans p3.2.2
  · have baseHead : small.heads (texHierarchyPhysicalPayloadScratchMaterial 4)=c.heads 8:=congrFun nextHeads 8
    rw [actual]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 4) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 4)+Int.ofNat j)).trans (p4.1 j hj)
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 4) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 4)+Int.ofNat (texActualOriginalMotionFinEquivMaterial (row.move 1)).val)).trans p4.2.1
    · rw [←baseHead]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 4) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 4)-1)).trans p4.2.2
  · intro i lo hi
    have not0 : i≠0:=by intro eq;subst i;omega
    have head : out.heads i=c.heads i:=by rw [actual];exact finalHeads i not0
    rw [head,actual]
    have cases7 : i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8:=by omega
    rcases cases7 with eq|eq|eq|eq|eq|eq|eq
    · subst i
      exact (atTape 2 (c.heads 2-1)).trans ((held 2 (by decide) _).trans key0.2.2)
    · subst i
      exact (atTape 3 (c.heads 3-1)).trans ((held 3 (by decide) _).trans key1.2.2)
    · subst i
      have h : small.heads (texHierarchyPhysicalPayloadScratchMaterial 0)=c.heads 4:=congrFun nextHeads 4
      rw [←h]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 0) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 0)-1)).trans p0.2.2
    · subst i
      have h : small.heads (texHierarchyPhysicalPayloadScratchMaterial 1)=c.heads 5:=congrFun nextHeads 5
      rw [←h]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 1) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 1)-1)).trans p1.2.2
    · subst i
      have h : small.heads (texHierarchyPhysicalPayloadScratchMaterial 2)=c.heads 6:=congrFun nextHeads 6
      rw [←h]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 2) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 2)-1)).trans p2.2.2
    · subst i
      have h : small.heads (texHierarchyPhysicalPayloadScratchMaterial 3)=c.heads 7:=congrFun nextHeads 7
      rw [←h]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 3) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 3)-1)).trans p3.2.2
    · subst i
      have h : small.heads (texHierarchyPhysicalPayloadScratchMaterial 4)=c.heads 8:=congrFun nextHeads 8
      rw [←h]
      exact (atTape (texHierarchyPhysicalPayloadScratchMaterial 4) (small.heads (texHierarchyPhysicalPayloadScratchMaterial 4)-1)).trans p4.2.2
  · intro t ht impossible
    have rightAvoid : ∀ j<searchPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) j rightSeed).state≠.inr (.inr ()):=by
      intro j hj eq
      have proj:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=3) texHierarchyPhysicalSearchAndFivePayloadTableMaterial rightSeed j).1
      rw [localSeed] at proj
      have state : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalSearchAndFivePayloadTableMaterial) j smallSeed).state=.inr (.inr ()):=
        (congrArg (fun y=>y.state) proj).symm.trans eq
      rw [paidEq] at hj
      exact rightFirst j hj state
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInstructionReadSearchGateMaterial rawSeed readPaid searchPaid
      (.inl (.inl (.inl (true,.inl 0)))) early hit (fun st=>st=.inr (.inr ())) (fun j hj=>rightAvoid j hj) t ht)
      ⟨.inr (.inr ()),impossible,rfl⟩

end TwoTapes.Physical.Preparation
