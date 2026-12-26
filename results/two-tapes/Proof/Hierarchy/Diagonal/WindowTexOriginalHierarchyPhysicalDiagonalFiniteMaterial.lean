module
public import WindowTexOriginalHierarchyPhysicalDiagonalFixedTableMaterial
public import WindowTexActualSelectedFixedFiniteControlMaterial
public import WindowTexActualFiniteRootLogicalAlphabetChoiceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- An explicit finite controller/alphabet code, as used for
all other literal finite physical controllers. -/
class TexHierarchyPhysicalFiniteCodeMaterial (α : Type) where
  width : Nat
  equiv : α≃Fin width

instance texHierarchyPhysicalFinCodeMaterial (n : Nat):TexHierarchyPhysicalFiniteCodeMaterial (Fin n):=
  ⟨n,Equiv.refl (Fin n)⟩

instance texHierarchyPhysicalBoolCodeMaterial : TexHierarchyPhysicalFiniteCodeMaterial Bool:=
  ⟨2,texActualFiniteRootBitEquivMaterial⟩

instance texHierarchyPhysicalMotionCodeMaterial : TexHierarchyPhysicalFiniteCodeMaterial TwoTapes.StagedDecoder.Motion:=
  ⟨3,texActualOriginalMotionFinEquivMaterial⟩

instance texHierarchyPhysicalUnitCodeMaterial : TexHierarchyPhysicalFiniteCodeMaterial Unit where
  width:=1
  equiv:={
    toFun := fun _=>0
    invFun := fun _=>()
    left_inv := fun x=>by cases x;rfl
    right_inv := fun x=>by apply Fin.ext;have h:=x.isLt;omega
  }

instance texHierarchyPhysicalSumCodeMaterial {α β : Type} [a:TexHierarchyPhysicalFiniteCodeMaterial α] [b:TexHierarchyPhysicalFiniteCodeMaterial β]:
    TexHierarchyPhysicalFiniteCodeMaterial (α⊕β):=
  ⟨a.width+b.width,(Equiv.sumCongr a.equiv b.equiv).trans finSumFinEquiv⟩

instance texHierarchyPhysicalProdCodeMaterial {α β : Type} [a:TexHierarchyPhysicalFiniteCodeMaterial α] [b:TexHierarchyPhysicalFiniteCodeMaterial β]:
    TexHierarchyPhysicalFiniteCodeMaterial (α×β):=
  ⟨a.width*b.width,(Equiv.prodCongr a.equiv b.equiv).trans finProdFinEquiv⟩

instance texHierarchyPhysicalOptionCodeMaterial {α : Type} [a:TexHierarchyPhysicalFiniteCodeMaterial α]:
    TexHierarchyPhysicalFiniteCodeMaterial (Option α) where
  width:=a.width+1
  equiv:=(({
    toFun := fun x=>match x with
      | some u=>Sum.inl u
      | none=>Sum.inr ()
    invFun := fun x=>match x with
      | .inl u=>some u
      | .inr _=>none
    left_inv := fun x=>by cases x <;> rfl
    right_inv := fun x=>by rcases x with u|u <;> rfl
    }:Option α≃α⊕Unit).trans (Equiv.sumCongr a.equiv texHierarchyPhysicalUnitCodeMaterial.equiv)).trans finSumFinEquiv

@[instance_reducible] def texHierarchyPhysicalDiagonalClockFiniteCodeMaterial :
    TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalDiagonalClockControlMaterial:=
  let c0 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalBitLengthControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 2)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))
  let c1 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalClockJVControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c0) (b:=c0))
  let c2 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalClockJVHomeControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c1) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))
  let c3 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalClockSingletonDuplicateControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))
  let c4 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalClockReadyControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c3) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))
  let c5 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalWholeClockLeftControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c2) (b:=c4))
  let c6 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalLambdaProductsControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))
  let c7 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalLambdaTrialControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c6) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))
  let c8 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalLambdaCandidateIncrementControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))))
  let c9 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalLambdaRecoveryControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c8) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))))
  let c10 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalLambdaLoopControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c7) (b:=c9))
  let c11 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalWholeClockControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c5) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=c10) (b:=(texHierarchyPhysicalFinCodeMaterial 5)))))
  let c12 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalDiagonalClockControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=c11))) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))
  c12

@[instance_reducible] def texHierarchyPhysicalRigUniversalFiniteCodeMaterial :
    TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigUniversalControlMaterial:=
  let c13 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalDescriptionPrefixControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))
  let c14 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalDescriptionReadyLeftControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c13) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))
  let c15 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalDescriptionWidthControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))
  let c16 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigDescriptionControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c14) (b:=c15))
  let c17 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalDescriptionValidatorControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 8)) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalProdCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 8)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalProdCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 8)) (b:=(texHierarchyPhysicalFinCodeMaterial 5)))) (b:=texHierarchyPhysicalBoolCodeMaterial))))))
  let c18 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigValidateControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 8)) (b:=c17))) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))
  let c19 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigDescriptionValidatedControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c16) (b:=c18))
  let c20 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInputBlockControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalProdCodeMaterial (a:=texHierarchyPhysicalMotionCodeMaterial) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))))
  let c21 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInputLoaderReturnControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalProdCodeMaterial (a:=texHierarchyPhysicalMotionCodeMaterial) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))))
  let c22 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigLoaderControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=c20) (b:=texHierarchyPhysicalUnitCodeMaterial))) (b:=c21))
  let c23 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigInputLoadedControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c19) (b:=c22))
  let c24 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigInitializeControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c23) (b:=(texHierarchyPhysicalFinCodeMaterial 5)))
  let c25 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalFieldControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalProdCodeMaterial (a:=texHierarchyPhysicalBoolCodeMaterial) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))
  let c26 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalKeyCarryControlMaterial:=(texHierarchyPhysicalProdCodeMaterial (a:=texHierarchyPhysicalBoolCodeMaterial) (b:=c25))
  let c27 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalTwoKeyControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c26) (b:=c26))
  let c28 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalThreeKeyControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c26) (b:=c27))
  let c29 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalLabeledSearchRowControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c28) (b:=(texHierarchyPhysicalFinCodeMaterial 7)))
  let c30 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalFivePayloadCopyControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalProdCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))))) (b:=texHierarchyPhysicalUnitCodeMaterial))
  let c31 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInstructionSearchControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c29) (b:=c30))
  let c32 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInstructionReadSearchControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=c31))
  let c33 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalWriteThreeControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalProdCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 3)) (b:=(texHierarchyPhysicalFinCodeMaterial 4)))) (b:=texHierarchyPhysicalUnitCodeMaterial))
  let c34 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalBlockMotionControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 4)) (b:=texHierarchyPhysicalMotionCodeMaterial))) (b:=(texHierarchyPhysicalProdCodeMaterial (a:=texHierarchyPhysicalMotionCodeMaterial) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))))
  let c35 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInstructionMoveControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c34) (b:=c34))
  let c36 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInstructionApplyControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c33) (b:=c35))
  let c37 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInstructionBodyControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c32) (b:=c36))
  let c38 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalInstructionCycleControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c37) (b:=(texHierarchyPhysicalFinCodeMaterial 3)))
  let c39 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalHaltAwareControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=(texHierarchyPhysicalFinCodeMaterial 5)) (b:=c38))
  let c40 : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalRigUniversalControlMaterial:=(texHierarchyPhysicalSumCodeMaterial (a:=c24) (b:=c39))
  c40

/-- Explicit finite D26 control composition with no dependent
large typeclass search. -/
@[instance_reducible] def texHierarchyPhysicalDiagonalControllerFiniteMaterial :
    TexHierarchyPhysicalFiniteCodeMaterial (Fin 2⊕TexHierarchyPhysicalDiagonalPhaseControlMaterial):=
  texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalFinCodeMaterial 2)
    (b:=texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalDiagonalClockFiniteCodeMaterial)
      (b:=texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalRigUniversalFiniteCodeMaterial) (b:=texHierarchyPhysicalBoolCodeMaterial)))

@[instance_reducible] def texHierarchyPhysicalDiagonalAlphabetFiniteMaterial :
    TexHierarchyPhysicalFiniteCodeMaterial (Option Bool):=texHierarchyPhysicalOptionCodeMaterial (a:=texHierarchyPhysicalBoolCodeMaterial)

end TwoTapes.Physical.Preparation
