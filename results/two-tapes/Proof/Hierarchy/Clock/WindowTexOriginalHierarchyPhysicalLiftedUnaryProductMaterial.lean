module
public import WindowTexOriginalHierarchyPhysicalThreeHeadLiftRunMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyWholeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual repeated-template product on three designated
tapes inside a fixed larger ordinary interpreter. A physical
unary n and positive template lambda produce exactly n*lambda
marks and a real delimiter. All unused heads and all unused
tapes have exact custody; the two operand tapes are read-only. -/
theorem texHierarchyPhysicalLiftedUnaryProductMaterial {p : Nat}
    (i0 i1 i2 : Fin p) (a01 : i0≠i1) (a02 : i0≠i2) (a12 : i1≠i2)
    (n lambda : Nat) (positive : 0<lambda)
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
    paid≤5*n*lambda+1 ∧ out.state=3 ∧ out.heads i0=c.heads i0+Int.ofNat n ∧
    out.heads i1=c.heads i1 ∧ out.heads i2=c.heads i2+Int.ofNat (n*lambda) ∧
    (∀ z,out.tape (i0,z)=c.tape (i0,z)) ∧ (∀ z,out.tape (i1,z)=c.tape (i1,z)) ∧
    (∀ j<n*lambda,out.tape (i2,c.heads i2+Int.ofNat j)=some true) ∧
    out.tape (i2,c.heads i2+Int.ofNat (n*lambda))=some false ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → out.heads i=c.heads i) ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  intro T paid out
  let seed:=texHierarchyThreeHeadProjectMaterial i0 i1 i2 c
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryClockCopyTableMaterial) paid seed
  obtain ⟨bound,done,h0,h1,h2,source0,source1,marks,delimiter⟩:=texHierarchyPhysicalClockCopyWholeMaterial
    n lambda seed positive mode input inputEnd template templateEnd templateHome
  have lifted:=texHierarchyThreeHeadLiftRunMaterial i0 i1 i2 a01 a02 a12 texHierarchyPhysicalUnaryClockCopyTableMaterial c paid
  have same : texHierarchyThreeHeadProjectMaterial i0 i1 i2 out=localOut:=lifted.1
  have stateEq : out.state=localOut.state:=congrArg (fun x=>x.state) same
  have head0 : out.heads i0=localOut.heads 0:=congrArg (fun x=>x.heads 0) same
  have head1 : out.heads i1=localOut.heads 1:=congrArg (fun x=>x.heads 1) same
  have head2 : out.heads i2=localOut.heads 2:=congrArg (fun x=>x.heads 2) same
  have tape0 (z : Int) : out.tape (i0,z)=localOut.tape (0,z):=congrArg (fun x=>x.tape (0,z)) same
  have tape1 (z : Int) : out.tape (i1,z)=localOut.tape (1,z):=congrArg (fun x=>x.tape (1,z)) same
  have tape2 (z : Int) : out.tape (i2,z)=localOut.tape (2,z):=congrArg (fun x=>x.tape (2,z)) same
  refine ⟨bound,stateEq.trans done,head0.trans h0,head1.trans h1,head2.trans h2,?_,?_,?_,?_,lifted.2.1,lifted.2.2⟩
  · intro z
    exact (tape0 z).trans (source0 z)
  · intro z
    exact (tape1 z).trans (source1 z)
  · intro j hj
    exact (tape2 (c.heads i2+Int.ofNat j)).trans (marks j hj)
  · exact (tape2 (c.heads i2+Int.ofNat (n*lambda))).trans delimiter

end TwoTapes.Physical.Preparation
