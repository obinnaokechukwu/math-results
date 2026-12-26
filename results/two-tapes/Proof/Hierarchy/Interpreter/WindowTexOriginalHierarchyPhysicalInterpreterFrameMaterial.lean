module
public import WindowTexOriginalHierarchyPhysicalInterpreterCycleTableMaterial
public import WindowTexOriginalHierarchyPhysicalEncodedBlocksInvariantMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal ordinary interpreter frame on the twelve physical
tapes. The copied table, actual state and fixed width rulers,
both entire encoded working tapes and actual heads, and
independent scratch home sentinels are explicit. The frame
contains no future run, oracle, paid clock, or transition
assumption. It is the invariant to be proved by actual
single-cycle simulation and initial loading. -/
structure TexHierarchyPhysicalInterpreterFrameMaterial {q a : Nat} {Q : Type}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 Q (Option Bool)) : Prop where
  description : TexHierarchyUnaryFieldsTapeChartMaterial (fun z=>c.tape (0,z)) (c.heads 0)
    (texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T))
  descriptionHome : c.tape (0,c.heads 0-1)=none
  state : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) x.state.val
  width : TexHierarchyPhysicalUnaryOperandMaterial c 11 (c.heads 11) a
  scratchHome : ∀ i : Fin 12,2≤i.val → i.val≤8 → c.tape (i,c.heads i-1)=none
  leftHead : c.heads 9=texHierarchyPhysicalBlockAddressMaterial (base 0) a (x.heads 0)
  rightHead : c.heads 10=texHierarchyPhysicalBlockAddressMaterial (base 1) a (x.heads 1)
  leftTape : TexHierarchyPhysicalEncodedTapeMaterial (fun z=>c.tape (9,z)) (base 0) (fun z=>x.tape (0,z))
  rightTape : TexHierarchyPhysicalEncodedTapeMaterial (fun z=>c.tape (10,z)) (base 1) (fun z=>x.tape (1,z))

end TwoTapes.Physical.Preparation
