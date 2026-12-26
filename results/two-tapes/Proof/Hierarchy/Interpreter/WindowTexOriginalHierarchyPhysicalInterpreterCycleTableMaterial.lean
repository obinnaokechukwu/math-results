module
public import WindowTexOriginalHierarchyPhysicalReadTwoWorkKeysMaterial
public import WindowTexOriginalHierarchyPhysicalSearchAndFivePayloadFenceMaterial
public import WindowTexOriginalHierarchyPhysicalWriteThreeWholeMaterial
public import WindowTexOriginalHierarchyPhysicalMoveTwoWorkHeadsMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionHomeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

abbrev TexHierarchyPhysicalInstructionSearchControlMaterial :=
  TexHierarchyPhysicalLabeledSearchRowControlMaterial⊕TexHierarchyPhysicalFivePayloadCopyControlMaterial
abbrev TexHierarchyPhysicalInstructionReadSearchControlMaterial :=
  (Fin 4⊕Fin 4)⊕TexHierarchyPhysicalInstructionSearchControlMaterial
abbrev TexHierarchyPhysicalInstructionMoveControlMaterial :=
  TexHierarchyPhysicalBlockMotionControlMaterial⊕TexHierarchyPhysicalBlockMotionControlMaterial
abbrev TexHierarchyPhysicalInstructionApplyControlMaterial :=
  TexHierarchyPhysicalWriteThreeControlMaterial⊕TexHierarchyPhysicalInstructionMoveControlMaterial
abbrev TexHierarchyPhysicalInstructionBodyControlMaterial :=
  TexHierarchyPhysicalInstructionReadSearchControlMaterial⊕TexHierarchyPhysicalInstructionApplyControlMaterial
abbrev TexHierarchyPhysicalInstructionCycleControlMaterial :=
  TexHierarchyPhysicalInstructionBodyControlMaterial⊕Fin 3

def texHierarchyPhysicalInstructionReadSearchGateMaterial (q : Fin 4⊕Fin 4) :
    Option TexHierarchyPhysicalInstructionSearchControlMaterial :=
  match q with
  | .inr j=>if j=2 then some (.inl (.inl (.inl (true,.inl 0)))) else none
  | _=>none

def texHierarchyPhysicalInstructionReadSearchTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalInstructionReadSearchControlMaterial (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalReadTwoWorkKeysTableMaterial
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=3) texHierarchyPhysicalSearchAndFivePayloadTableMaterial)
    texHierarchyPhysicalInstructionReadSearchGateMaterial

def texHierarchyPhysicalInstructionApplyGateMaterial (q : TexHierarchyPhysicalWriteThreeControlMaterial) :
    Option TexHierarchyPhysicalInstructionMoveControlMaterial :=
  match q with
  | .inr _=>some (.inl (.inl (.inl 0)))
  | _=>none

def texHierarchyPhysicalInstructionApplyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalInstructionApplyControlMaterial (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalWriteThreeTableMaterial
    texHierarchyPhysicalMoveTwoWorkHeadsTableMaterial texHierarchyPhysicalInstructionApplyGateMaterial

def texHierarchyPhysicalInstructionBodyGateMaterial (q : TexHierarchyPhysicalInstructionReadSearchControlMaterial) :
    Option TexHierarchyPhysicalInstructionApplyControlMaterial :=
  match q with
  | .inr (.inr (.inr _))=>some (.inl (.inl (0,0)))
  | _=>none

def texHierarchyPhysicalInstructionBodyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalInstructionBodyControlMaterial (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalInstructionReadSearchTableMaterial
    texHierarchyPhysicalInstructionApplyTableMaterial texHierarchyPhysicalInstructionBodyGateMaterial

def texHierarchyPhysicalInstructionHomeGateMaterial (q : TexHierarchyPhysicalInstructionBodyControlMaterial) :
    Option (Fin 3) :=
  match q with
  | .inr (.inr (.inr (.inr (_,j))))=>if j=2 then some 0 else none
  | _=>none

def texHierarchyPhysicalInstructionCycleTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalInstructionBodyTableMaterial
    (texHierarchyPhysicalDescriptionHomeTableMaterial 0) texHierarchyPhysicalInstructionHomeGateMaterial

def texHierarchyPhysicalInstructionStartMaterial : TexHierarchyPhysicalInstructionCycleControlMaterial :=
  .inl (.inl (.inl (.inl 0)))

/-- One fixed physical ordinary interpreter table, whose
read/search/copy/write/move/home phases do not depend on the
machine description, its finite symbol count, tape locations,
or supplied future instructions. The final home row is reset by
one paid stationary echo instruction to the next cycle.
This is the literal static factory, not yet a whole-run claim. -/
def texHierarchyPhysicalInterpreterTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool) :=
  fun st xs=>match st with
  | .inr j=>if j=2 then ⟨texHierarchyPhysicalInstructionStartMaterial,xs,fun _=>.stay⟩
    else texHierarchyPhysicalInstructionCycleTableMaterial st xs
  | _=>texHierarchyPhysicalInstructionCycleTableMaterial st xs

end TwoTapes.Physical.Preparation
