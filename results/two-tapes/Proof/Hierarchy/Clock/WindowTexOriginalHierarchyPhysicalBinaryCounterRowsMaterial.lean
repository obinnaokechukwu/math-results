module
public import WindowTexOriginalHierarchyPhysicalUnaryDoubleRowsMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Literal ordinary two-tape unary-to-binary counter. State 0
consumes a real unary input mark; state 1 propagates carry over
low-order ones, producing zeros; the first zero or blank receives
a one and reverses the head. State 2 rewinds over the actual
binary digits to its independent left blank and returns to the
first counter cell; state 3 stops on the input delimiter.
No numerical input length is stored in finite control. -/
def texHierarchyPhysicalBinaryCounterTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 5) (Option Bool):=
  fun st xs=>
    if st=0 then
      match xs 0 with
      | some true=>⟨1,xs,fun i=>if i=0 then .right else .stay⟩
      | some false=>⟨3,xs,fun _=>.stay⟩
      | none=>⟨4,xs,fun _=>.stay⟩
    else if st=1 then
      match xs 1 with
      | some true=>⟨1,fun i=>if i=0 then xs 0 else some false,fun i=>if i=0 then .stay else .right⟩
      | some false | none=>⟨2,fun i=>if i=0 then xs 0 else some true,fun i=>if i=0 then .stay else .left⟩
    else if st=2 then
      match xs 1 with
      | some _=>⟨2,xs,fun i=>if i=0 then .stay else .left⟩
      | none=>⟨0,xs,fun i=>if i=0 then .stay else .right⟩
    else ⟨st,xs,fun _=>.stay⟩

theorem texHierarchyBinaryCounterInputRowMaterial (xs : Fin 2→Option Bool) (mark : xs 0=some true):
    texHierarchyPhysicalBinaryCounterTableMaterial 0 xs=⟨1,xs,fun i=>if i=0 then .right else .stay⟩ :=by
  simp [texHierarchyPhysicalBinaryCounterTableMaterial,mark]

theorem texHierarchyBinaryCounterEndRowMaterial (xs : Fin 2→Option Bool) (delimiter : xs 0=some false):
    texHierarchyPhysicalBinaryCounterTableMaterial 0 xs=⟨3,xs,fun _=>.stay⟩ :=by
  simp [texHierarchyPhysicalBinaryCounterTableMaterial,delimiter]

theorem texHierarchyBinaryCounterCarryRowMaterial (xs : Fin 2→Option Bool) (mark : xs 1=some true):
    texHierarchyPhysicalBinaryCounterTableMaterial 1 xs=
      ⟨1,fun i=>if i=0 then xs 0 else some false,fun i=>if i=0 then .stay else .right⟩ :=by
  simp [texHierarchyPhysicalBinaryCounterTableMaterial,mark]

theorem texHierarchyBinaryCounterWriteRowMaterial (xs : Fin 2→Option Bool) (stop : xs 1≠some true):
    texHierarchyPhysicalBinaryCounterTableMaterial 1 xs=
      ⟨2,fun i=>if i=0 then xs 0 else some true,fun i=>if i=0 then .stay else .left⟩ :=by
  cases read : xs 1 with
  | none=>simp [texHierarchyPhysicalBinaryCounterTableMaterial,read]
  | some b=>
    cases b with
    | false=>simp [texHierarchyPhysicalBinaryCounterTableMaterial,read]
    | true=>exact False.elim (stop read)

theorem texHierarchyBinaryCounterRewindRowMaterial (xs : Fin 2→Option Bool) (b : Bool) (bit : xs 1=some b):
    texHierarchyPhysicalBinaryCounterTableMaterial 2 xs=
      ⟨2,xs,fun i=>if i=0 then .stay else .left⟩ :=by
  simp [texHierarchyPhysicalBinaryCounterTableMaterial,bit]

theorem texHierarchyBinaryCounterHomeRowMaterial (xs : Fin 2→Option Bool) (sentinel : xs 1=none):
    texHierarchyPhysicalBinaryCounterTableMaterial 2 xs=
      ⟨0,xs,fun i=>if i=0 then .stay else .right⟩ :=by
  simp [texHierarchyPhysicalBinaryCounterTableMaterial,sentinel]

end TwoTapes.Physical.Preparation
