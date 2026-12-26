module
public import WindowTexOriginalHierarchyPhysicalLabeledSearchFirstMaterial
public import WindowTexOriginalHierarchyPhysicalLabeledSearchPayloadChartMaterial
public import WindowTexOriginalHierarchyLabeledTableLookupFieldsMaterial
public import WindowTexOriginalHierarchyPhysicalFivePayloadCopyWholeMaterial
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalSearchPayloadGateMaterial (st : TexHierarchyPhysicalLabeledSearchRowControlMaterial) :
    Option TexHierarchyPhysicalFivePayloadCopyControlMaterial :=
  match st with
  | .inl (.inr (.inr (true,.inr (true,q))))=>if q=2 then some (.inl (0,.inl 0)) else none
  | _=>none

def texHierarchyPhysicalSearchAndFivePayloadTableMaterial :
    TexHierarchyOrdinaryTableMaterial 9 (TexHierarchyPhysicalLabeledSearchRowControlMaterial⊕TexHierarchyPhysicalFivePayloadCopyControlMaterial) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=5) texHierarchyPhysicalLabeledSearchLoopTableMaterial)
    texHierarchyPhysicalFivePayloadCopyTableMaterial texHierarchyPhysicalSearchPayloadGateMaterial

/-- From the actual physically loaded finite machine table and
three scanned unary key counters, one fixed nine-tape table
finds the true first matching row and then physically copies
that exact five-field payload into the five scratch tapes.
The table is fixed independently of q,a, the encoded states
and symbols, and the number of rows. -/
theorem texHierarchyPhysicalSearchAndFivePayloadMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2→Fin a)
    (c : TexHierarchyOrdinaryConfigurationMaterial 9 TexHierarchyPhysicalKeyCarryControlMaterial (Option Bool))
    (mode : c.state=(true,.inl 0))
    (loaded : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0)
      (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial original)))
    (key0 : ∀ j<state.val,c.tape (1,c.heads 1+Int.ofNat j)=some true)
    (end0 : c.tape (1,c.heads 1+Int.ofNat state.val)=some false) (home0 : c.tape (1,c.heads 1-1)=none)
    (key1 : ∀ j<(scan 0).val,c.tape (2,c.heads 2+Int.ofNat j)=some true)
    (end1 : c.tape (2,c.heads 2+Int.ofNat (scan 0).val)=some false) (home1 : c.tape (2,c.heads 2-1)=none)
    (key2 : ∀ j<(scan 1).val,c.tape (3,c.heads 3+Int.ofNat j)=some true)
    (end2 : c.tape (3,c.heads 3+Int.ofNat (scan 1).val)=some false) (home2 : c.tape (3,c.heads 3-1)=none)
    (scratchHomes : ∀ j : Fin 5,c.tape (texHierarchyPhysicalPayloadScratchMaterial j,c.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none) :
    let key:=(state.val,(scan 0).val,(scan 1).val)
    let rows:=texHierarchyLabeledTableRowsMaterial original
    let row:=original state scan
    let n0:=row.state.val
    let n1:=(row.write 0).val
    let n2:=(row.write 1).val
    let n3:=(texActualOriginalMotionFinEquivMaterial (row.move 0)).val
    let n4:=(texActualOriginalMotionFinEquivMaterial (row.move 1)).val
    let searchPaid:=texHierarchyPhysicalLabeledSearchPaidMaterial key rows
    let copyPaid:=(n0+1+1+(n0+2)+1)+(n1+1+1+(n1+2)+1)+(n2+1+1+(n2+2)+1)+(n3+1+1+(n3+2)+1)+(n4+1+1+(n4+2)+1)
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalSearchAndFivePayloadTableMaterial)
      (searchPaid+1+copyPaid) seed
    out.state=.inr (.inr ()) ∧
    (∀ i,i≠0 → out.heads i=c.heads i) ∧
    (∀ i : Fin 9,i.val<4 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 0) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 0)) n0 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 1) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 1)) n1 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 2) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 2)) n2 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 3) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 3)) n3 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out (texHierarchyPhysicalPayloadScratchMaterial 4) (c.heads (texHierarchyPhysicalPayloadScratchMaterial 4)) n4 :=by
  intro key rows row n0 n1 n2 n3 n4 searchPaid copyPaid seed out
  let T:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=5) texHierarchyPhysicalLabeledSearchLoopTableMaterial
  let U:=texHierarchyPhysicalFivePayloadCopyTableMaterial
  let raw:=texHierarchyPhysicalPrefixProjectMaterial (p:=4) (r:=5) c
  let leftSeed : TexHierarchyOrdinaryConfigurationMaterial 9 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalLabeledSearchRowControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl raw)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) searchPaid leftSeed
  have lookup : texHierarchyLabeledLookupMaterial key rows=some [n0,n1,n2,n3,n4]:=texHierarchyLabeledTableLookupFieldsMaterial original state scan
  have five : ∀ r∈rows,r.2.length=5:=by
    intro r member
    change r∈texHierarchyLabeledTableRowsMaterial original at member
    unfold texHierarchyLabeledTableRowsMaterial at member
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp member
    rw [←eq]
    rfl
  obtain ⟨done,head,parked,echo⟩:=texHierarchyPhysicalLabeledSearchMeasuredMaterial rows state.val (scan 0).val (scan 1).val
    [n0,n1,n2,n3,n4] lookup five raw mode loaded key0 end0 home0 key1 end1 home1 key2 end2 home2
  have first:=texHierarchyPhysicalLabeledSearchFirstMaterial rows state.val (scan 0).val (scan 1).val
    [n0,n1,n2,n3,n4] lookup five raw mode loaded key0 end0 home0 key1 end1 home1 key2 end2 home2
  have localSeed : texHierarchyPhysicalPrefixProjectMaterial (p:=4) (r:=5) leftSeed=smallSeed:=rfl
  have early : ∀ t<searchPaid,texHierarchyPhysicalSearchPayloadGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state=none:=by
    intro t ht
    have proj:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=5) texHierarchyPhysicalLabeledSearchLoopTableMaterial leftSeed t).1
    rw [localSeed] at proj
    have stateEq : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state=
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalLabeledSearchLoopTableMaterial) t smallSeed).state:=
        congrArg (fun x=>x.state) proj
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state≠.inl (.inr (.inr (true,.inr (true,2)))):=by
      rw [stateEq];exact first t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t leftSeed).state
    change texHierarchyPhysicalSearchPayloadGateMaterial st=none
    cases eq : st with
    | inr _=>rfl
    | inl x=>
      cases x with
      | inl _=>rfl
      | inr y=>
        cases y with
        | inl _=>rfl
        | inr pair=>
          rcases pair with ⟨b,z⟩
          cases b with
          | false=>rfl
          | true=>
            cases z with
            | inl _=>rfl
            | inr pair=>
              rcases pair with ⟨d,j⟩
              cases d with
              | false=>rfl
              | true=>
                have neq : j≠2:=by
                  intro same
                  apply absent
                  change st=.inl (.inr (.inr (true,.inr (true,2))))
                  rw [eq,same]
                simp [texHierarchyPhysicalSearchPayloadGateMaterial,neq]
  obtain ⟨projection,outerHeads,outerTape⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=5) texHierarchyPhysicalLabeledSearchLoopTableMaterial leftSeed searchPaid
  rw [localSeed] at projection
  have hit : texHierarchyPhysicalSearchPayloadGateMaterial mid.state=some (.inl (0,.inl 0)):=by
    have stateEq : mid.state=.inl (.inr (.inr (true,.inr (true,2)))):=(congrArg (fun x=>x.state) projection).trans done
    rw [stateEq]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 9 (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have sourceHead : next.heads 0=c.heads 0+Int.ofNat (texHierarchyPhysicalLabeledSearchOffsetMaterial key rows):=
    (congrArg (fun x=>x.heads 0) projection).trans head
  have nextHeads (i : Fin 9) (not0 : i≠0) : next.heads i=c.heads i:=by
    by_cases within : i.val<4
    · let j : Fin 4:=i.castLT within
      have same : Fin.castAdd 5 j=i:=Fin.ext rfl
      have notj : j≠0:=by intro eq;apply not0;rw [←same,eq];rfl
      rw [←same]
      exact (congrArg (fun x=>x.heads j) projection).trans (parked j notj)
    · exact outerHeads i (Nat.le_of_not_gt within)
  have nextTape (i : Fin 9) (z : Int) : next.tape (i,z)=c.tape (i,z):=by
    by_cases within : i.val<4
    · let j : Fin 4:=i.castLT within
      have same : Fin.castAdd 5 j=i:=Fin.ext rfl
      rw [←same]
      exact (congrArg (fun x=>x.tape (j,z)) projection).trans (congrFun echo (j,z))
    · exact outerTape i (Nat.le_of_not_gt within) z
  have truePayload : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>next.tape (0,z)) (next.heads 0) [n0,n1,n2,n3,n4]:=by
    have source : (fun z=>next.tape (0,z))=(fun z=>c.tape (0,z)):=funext (nextTape 0)
    rw [sourceHead,source]
    exact texHierarchyPhysicalLabeledSearchPayloadChartMaterial _ _ key rows [n0,n1,n2,n3,n4] lookup loaded
  have fresh : ∀ j : Fin 5,next.tape (texHierarchyPhysicalPayloadScratchMaterial j,next.heads (texHierarchyPhysicalPayloadScratchMaterial j)-1)=none:=by
    intro j
    have outside : (texHierarchyPhysicalPayloadScratchMaterial j).val≥4:=by
      change j.val+4≥4
      omega
    have h : next.heads (texHierarchyPhysicalPayloadScratchMaterial j)=c.heads (texHierarchyPhysicalPayloadScratchMaterial j):=outerHeads _ outside
    rw [h]
    exact (nextTape _ _).trans (scratchHomes j)
  obtain ⟨term,_endHead,kept,held,r0,r1,r2,r3,r4⟩:=
    texHierarchyPhysicalFivePayloadCopyWholeMaterial n0 n1 n2 n3 n4 next rfl truePayload fresh
  let rightSeed:=texHierarchyOrdinaryRetagMaterial (texHierarchyPhysicalFivePayloadRetagMaterial 0) (texHierarchyOrdinaryRetagMaterial Sum.inl next)
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) copyPaid rightSeed
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalSearchPayloadGateMaterial leftSeed searchPaid copyPaid (.inl (0,.inl 0)) early hit
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · intro i hi;rw [actual];exact (kept i hi).trans (nextHeads i hi)
  · intro i hi z;rw [actual];exact (held i hi z).trans (nextTape i z)
  · have home : next.heads (texHierarchyPhysicalPayloadScratchMaterial 0)=c.heads (texHierarchyPhysicalPayloadScratchMaterial 0):=nextHeads _ (by decide)
    rw [actual,←home]
    exact r0
  · have home : next.heads (texHierarchyPhysicalPayloadScratchMaterial 1)=c.heads (texHierarchyPhysicalPayloadScratchMaterial 1):=nextHeads _ (by decide)
    rw [actual,←home]
    exact r1
  · have home : next.heads (texHierarchyPhysicalPayloadScratchMaterial 2)=c.heads (texHierarchyPhysicalPayloadScratchMaterial 2):=nextHeads _ (by decide)
    rw [actual,←home]
    exact r2
  · have home : next.heads (texHierarchyPhysicalPayloadScratchMaterial 3)=c.heads (texHierarchyPhysicalPayloadScratchMaterial 3):=nextHeads _ (by decide)
    rw [actual,←home]
    exact r3
  · have home : next.heads (texHierarchyPhysicalPayloadScratchMaterial 4)=c.heads (texHierarchyPhysicalPayloadScratchMaterial 4):=nextHeads _ (by decide)
    rw [actual,←home]
    exact r4

end TwoTapes.Physical.Preparation
