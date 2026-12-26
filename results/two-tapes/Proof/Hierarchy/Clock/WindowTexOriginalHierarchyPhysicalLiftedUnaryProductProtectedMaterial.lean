module
public import WindowTexOriginalHierarchyPhysicalLiftedUnaryProductMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryProductProtectedMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual lifted unary product inherits the real output
exterior and actual preterminal firstness from the same local
physical run. Its measured output may therefore enter a real
reset bank without a second independent product computation. -/
theorem texHierarchyPhysicalLiftedUnaryProductProtectedMaterial {p : Nat}
    (i0 i1 i2 : Fin p) (a01 : i0≠i1) (a02 : i0≠i2) (a12 : i1≠i2)
    (n lambda : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ j<n,c.tape (i0,c.heads i0+Int.ofNat j)=some true)
    (inputEnd : c.tape (i0,c.heads i0+Int.ofNat n)=some false)
    (template : ∀ j<lambda,c.tape (i1,c.heads i1+Int.ofNat j)=some true)
    (templateEnd : c.tape (i1,c.heads i1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (i1,c.heads i1-1)=none):
    let T:=texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 texHierarchyPhysicalUnaryClockCopyTableMaterial
    let paid:=n*(2*lambda+3)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c
    (∀ z,z<c.heads i2∨c.heads i2+Int.ofNat (n*lambda)<z → out.tape (i2,z)=c.tape (i2,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠3) :=by
  intro T paid out
  let seed:=texHierarchyThreeHeadProjectMaterial i0 i1 i2 c
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) paid seed
  have exterior:=texHierarchyPhysicalUnaryProductExteriorMaterial n lambda seed mode input inputEnd template templateEnd templateHome
  have same : texHierarchyThreeHeadProjectMaterial i0 i1 i2 out=localOut:=
    (texHierarchyThreeHeadLiftRunMaterial i0 i1 i2 a01 a02 a12 texHierarchyPhysicalUnaryClockCopyTableMaterial c paid).1
  refine ⟨?_,?_⟩
  · intro z outside
    have tape : out.tape (i2,z)=localOut.tape (2,z):=congrArg (fun x=>x.tape (2,z)) same
    exact tape.trans (exterior z outside)
  · intro t before impossible
    have atClock:= (texHierarchyThreeHeadLiftRunMaterial i0 i1 i2 a01 a02 a12 texHierarchyPhysicalUnaryClockCopyTableMaterial c t).1
    have stateEq : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) t seed).state:=
      congrArg (fun x=>x.state) atClock
    exact texHierarchyPhysicalUnaryProductFirstMaterial n lambda seed mode input template templateEnd templateHome t before
      (stateEq.symm.trans impossible)

end TwoTapes.Physical.Preparation
