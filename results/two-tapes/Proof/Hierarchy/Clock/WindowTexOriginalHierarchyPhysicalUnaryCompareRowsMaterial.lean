module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed finite unary equality comparator on two physical tapes.
State 0 has seen equal prefixes, state 1 remembers a difference;
state 2/3 stops equal/unequal, 4 rejects a malformed missing bit.
Each head moves right only when its own scanned symbol is a one;
it stays on its zero delimiter while the other head finishes.
All symbols are echoed. No length is carried in finite control. -/
def texHierarchyUnaryCompareNextMaterial (st : Fin 5) (left right : Option Bool):
    Fin 5×(Fin 2→TwoTapes.StagedDecoder.Motion):=
  if st=0∨st=1 then
    match left,right with
    | some true,some true=>(st,fun _=>.right)
    | some false,some false=>(if st=0 then 2 else 3,fun _=>.stay)
    | some true,some false=>(1,fun i=>if i=0 then .right else .stay)
    | some false,some true=>(1,fun i=>if i=0 then .stay else .right)
    | _,_=>(4,fun _=>.stay)
  else (st,fun _=>.stay)

def texHierarchyPhysicalUnaryCompareTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 5) (Option Bool):=
  fun st xs=>
    let next:=texHierarchyUnaryCompareNextMaterial st (xs 0) (xs 1)
    ⟨next.1,xs,next.2⟩

/-- Every physical row of the comparator is read-only at every
address, including malformed/terminal rows. -/
theorem texHierarchyPhysicalUnaryCompareTapeEchoMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool)):
    (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial c).tape=c.tape :=by
  funext z
  rcases z with ⟨i,z⟩
  change (if z=c.heads i then c.tape (i,c.heads i) else c.tape (i,z))=c.tape (i,z)
  by_cases atHead : z=c.heads i <;> simp [atHead]

/-- Exact one paid comparator row on actual unary bit symbols. The
state records whether a discrepancy has been seen; a head moves
one cell iff its own bit is one. -/
theorem texHierarchyPhysicalUnaryCompareBitStepMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (live : c.state=0∨c.state=1) (left right : Bool)
    (leftRead : c.tape (0,c.heads 0)=some left)
    (rightRead : c.tape (1,c.heads 1)=some right):
    let out:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryCompareTableMaterial c
    out.state=(if left&&right then c.state else if !left && !right then (if c.state=0 then 2 else 3) else 1) ∧
    out.heads 0=c.heads 0+(if left then 1 else 0) ∧
    out.heads 1=c.heads 1+(if right then 1 else 0) ∧
    out.tape=c.tape :=by
  intro out
  refine ⟨?_,?_,?_,texHierarchyPhysicalUnaryCompareTapeEchoMaterial c⟩
  · change (texHierarchyUnaryCompareNextMaterial c.state (c.tape (0,c.heads 0)) (c.tape (1,c.heads 1))).1=_
    rw [leftRead,rightRead]
    cases left <;> cases right <;> simp [texHierarchyUnaryCompareNextMaterial,live]
  · change c.heads 0+((texHierarchyUnaryCompareNextMaterial c.state
      (c.tape (0,c.heads 0)) (c.tape (1,c.heads 1))).2 0).offset=_
    rw [leftRead,rightRead]
    cases left <;> cases right <;> simp [texHierarchyUnaryCompareNextMaterial,live,TwoTapes.StagedDecoder.Motion.offset]
  · change c.heads 1+((texHierarchyUnaryCompareNextMaterial c.state
      (c.tape (0,c.heads 0)) (c.tape (1,c.heads 1))).2 1).offset=_
    rw [leftRead,rightRead]
    cases left <;> cases right <;> simp [texHierarchyUnaryCompareNextMaterial,live,TwoTapes.StagedDecoder.Motion.offset]

end TwoTapes.Physical.Preparation
