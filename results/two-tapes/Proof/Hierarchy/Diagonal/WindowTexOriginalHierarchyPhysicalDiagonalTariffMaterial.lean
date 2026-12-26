module
public import WindowTexOriginalHierarchyPhysicalDiagonalLanguageOppositeMaterial
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual fixed-description input load/return tariff has
one affine dependence on the original input length. All other
actual setup charges are finite constants of the fixed e. -/
theorem texHierarchyPhysicalRigLoadPaidAffineMaterial (a n : Nat):
    texHierarchyPhysicalRigLoadPaidMaterial a n=(4*a+12)*n+4:=by
  unfold texHierarchyPhysicalRigLoadPaidMaterial
  ring

def texHierarchyPhysicalFixedDescriptionSetupCapMaterial (a m : Nat) (fields : List Nat):Nat :=
  texHierarchyPhysicalRigDescriptionPaidMaterial a m+texHierarchyPhysicalRigValidationPaidMaterial fields+4*a+22

theorem texHierarchyPhysicalRigSetupPaidCapMaterial (a m n : Nat) (fields : List Nat):
    texHierarchyPhysicalRigSetupPaidMaterial a m n fields+3≤
      texHierarchyPhysicalFixedDescriptionSetupCapMaterial a m fields*(n+1):=by
  let D:=texHierarchyPhysicalRigDescriptionPaidMaterial a m
  let V:=texHierarchyPhysicalRigValidationPaidMaterial fields
  let C:=texHierarchyPhysicalFixedDescriptionSetupCapMaterial a m fields
  have slope : 4*a+12≤C:=by dsimp [C,texHierarchyPhysicalFixedDescriptionSetupCapMaterial];omega
  have constant : D+V+14≤C:=by dsimp [C,texHierarchyPhysicalFixedDescriptionSetupCapMaterial,D,V];omega
  have linear : (4*a+12)*n≤C*n:=Nat.mul_le_mul_right n slope
  unfold texHierarchyPhysicalRigSetupPaidMaterial
  rw [texHierarchyPhysicalRigLoadPaidAffineMaterial]
  change D+1+V+1+((4*a+12)*n+4)+1+4+3≤C*(n+1)
  rw [Nat.mul_succ]
  omega

/-- Exact primitive fixed-description tariff of the actual
rig, including both canonical wrapper steps and its first
physical unary halt check, is bounded by A(n+1)+B t. -/
theorem texHierarchyPhysicalCanonicalFixedTariffMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a):
    ∃ A B : Nat,∀ n t,
      let T:=texHierarchyCanonicalMachineTableMaterial M
      let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
      let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
      texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) n fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)≤A*(n+1)+B*t:=by
  let T:=texHierarchyCanonicalMachineTableMaterial M
  let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
  let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
  let B:=texHierarchyPhysicalInterpreterCostCapMaterial T+3
  let C:=texHierarchyPhysicalFixedDescriptionSetupCapMaterial (a+3) (a+3+1+payload.length) fields
  let A:=C+2*B
  refine ⟨A,B,?_⟩
  intro n t
  dsimp only
  have cap : texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) n fields+3≤C*(n+1):=
    texHierarchyPhysicalRigSetupPaidCapMaterial _ _ _ _
  have extra : 2*B≤(2*B)*(n+1):=by
    have h:=Nat.mul_le_mul_left (2*B) (show 1≤n+1 by omega)
    simpa only [Nat.mul_one] using h
  change texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) n fields+1+(B*(t+2)+2)≤
    A*(n+1)+B*t
  calc
    _ = (texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) n fields+3+2*B)+B*t := by ring
    _ ≤ C*(n+1)+(2*B)*(n+1)+B*t := Nat.add_le_add_right (Nat.add_le_add cap extra) _
    _ = A*(n+1)+B*t := by dsimp only [A];ring

end TwoTapes.Physical.Preparation
