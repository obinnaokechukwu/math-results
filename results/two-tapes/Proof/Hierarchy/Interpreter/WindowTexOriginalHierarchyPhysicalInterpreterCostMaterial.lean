module
public import WindowTexOriginalHierarchyPhysicalInterpreterRepeatedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Concrete paid cost of the actual selected physical cycle
depends only on the fixed original finite row and its three
finite key indices, never on tape length or head position. -/
def texHierarchyPhysicalInterpreterKeyCostMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (state : Fin q) (scan : Fin 2→Fin a) : Nat :=
  let row:=T state scan
  let span:=texHierarchyPhysicalLabeledSearchOffsetMaterial (state.val,(scan 0).val,(scan 1).val)
    (texHierarchyLabeledTableRowsMaterial T)+texHierarchyUnaryFieldsLengthMaterial (texHierarchyTwoTapeInstructionFieldsMaterial row)
  (2*(scan 0).val+2)+1+(2*(scan 1).val+2)+1+
    texHierarchyPhysicalInstructionSearchPaidMaterial T state scan+1+
    texHierarchyPhysicalInstructionApplyPaidMaterial row+1+(span+2)+1

theorem texHierarchyPhysicalInterpreterKeyCostExactMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) :
    texHierarchyPhysicalInstructionCyclePaidMaterial T x+1=
      texHierarchyPhysicalInterpreterKeyCostMaterial T x.state (texHierarchyOrdinaryScanMaterial x):=by
  unfold texHierarchyPhysicalInstructionCyclePaidMaterial texHierarchyPhysicalInstructionBodyPaidMaterial
    texHierarchyPhysicalInstructionReadSearchPaidMaterial texHierarchyPhysicalInterpreterKeyCostMaterial
  dsimp only

def texHierarchyPhysicalInterpreterCostRosterMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) : List Nat :=
  List.ofFn fun i : Fin (q*(a*a))=>
    let entry:=(texHierarchyTwoTapeRowIndexEquivMaterial q a).symm i
    texHierarchyPhysicalInterpreterKeyCostMaterial T entry.1 (texHierarchyTwoTapeScanPairMaterial entry.2.1 entry.2.2)

def texHierarchyPhysicalInterpreterCostCapMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) : Nat :=
  (texHierarchyPhysicalInterpreterCostRosterMaterial T).foldr max 0

theorem texHierarchyListFoldMaximumMemberMaterial (xs : List Nat) (n : Nat) (member : n∈xs) :
    n≤xs.foldr max 0:=by
  induction xs with
  | nil=>cases member
  | cons a tail ih=>
    change n≤max a (tail.foldr max 0)
    rcases List.mem_cons.mp member with here|later
    · subst n;exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

/-- The actual paid length of every physical interpreted
transition (including the real reset) is uniformly bounded
by the explicit finite roster for this fixed original machine. -/
theorem texHierarchyPhysicalInterpreterCycleCostCapMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) :
    texHierarchyPhysicalInstructionCyclePaidMaterial T x+1≤texHierarchyPhysicalInterpreterCostCapMaterial T:=by
  rw [texHierarchyPhysicalInterpreterKeyCostExactMaterial]
  apply texHierarchyListFoldMaximumMemberMaterial
  let scan:=texHierarchyOrdinaryScanMaterial x
  let e:=texHierarchyTwoTapeRowIndexEquivMaterial q a
  let i:=e (x.state,scan 0,scan 1)
  unfold texHierarchyPhysicalInterpreterCostRosterMaterial
  apply List.mem_ofFn.mpr
  refine ⟨i,?_⟩
  change texHierarchyPhysicalInterpreterKeyCostMaterial T (e.symm (e (x.state,scan 0,scan 1))).1
      (texHierarchyTwoTapeScanPairMaterial (e.symm (e (x.state,scan 0,scan 1))).2.1
        (e.symm (e (x.state,scan 0,scan 1))).2.2)=texHierarchyPhysicalInterpreterKeyCostMaterial T x.state scan
  rw [e.symm_apply_apply,texHierarchyTwoTapeScanPairExactMaterial]

/-- The actual repeated physical interpreter from a real
loaded frame has a linear total measured cost in the number
of simulated original transitions, with the allowed fixed
description-dependent explicit coefficient. No arbitrary
time bound is assumed for the selected physical cycles. -/
theorem texHierarchyPhysicalInterpreterRepeatedCostMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (t : Nat)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) :
    texHierarchyPhysicalInterpreterRunPaidMaterial T t x≤texHierarchyPhysicalInterpreterCostCapMaterial T*t:=by
  induction t generalizing x with
  | zero=>simp [texHierarchyPhysicalInterpreterRunPaidMaterial]
  | succ t ih=>
    rw [texHierarchyPhysicalInterpreterRunPaidMaterial,Nat.mul_succ]
    have first:=texHierarchyPhysicalInterpreterCycleCostCapMaterial T x
    have later:=ih (texHierarchyOrdinaryStepMaterial T x)
    omega

end TwoTapes.Physical.Preparation
