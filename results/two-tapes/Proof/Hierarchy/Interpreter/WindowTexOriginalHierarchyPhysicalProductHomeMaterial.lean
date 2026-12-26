module
public import WindowTexOriginalHierarchyPhysicalLiftedUnaryProductProtectedMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeFirstMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalProductHomeGateMaterial (st : Fin 5):Option (Fin 4):=
  if st=3 then some 0 else none

def texHierarchyPhysicalProductHomeTableMaterial {p : Nat} (i0 i1 i2 : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 5⊕Fin 4) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 texHierarchyPhysicalUnaryClockCopyTableMaterial)
    (texHierarchyPhysicalUnaryHomeTableMaterial i2) texHierarchyPhysicalProductHomeGateMaterial

/-- The actual unary product followed by the actual bounded
output-head return to its own independent left blank sentinel.
This creates an actual n*lambda operand ready at its first
physical cell for a later multiplication/comparison, with the
literal explicit seam tick and no change to the counted marks. -/
theorem texHierarchyPhysicalProductHomeMaterial {p : Nat}
    (i0 i1 i2 : Fin p) (a01 : i0≠i1) (a02 : i0≠i2) (a12 : i1≠i2)
    (n lambda : Nat) (positive : 0<lambda)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ j<n,c.tape (i0,c.heads i0+Int.ofNat j)=some true)
    (inputEnd : c.tape (i0,c.heads i0+Int.ofNat n)=some false)
    (template : ∀ j<lambda,c.tape (i1,c.heads i1+Int.ofNat j)=some true)
    (templateEnd : c.tape (i1,c.heads i1+Int.ofNat lambda)=some false)
    (templateHome : c.tape (i1,c.heads i1-1)=none)
    (outputHome : c.tape (i2,c.heads i2-1)=none):
    let paid:=n*(2*lambda+3)+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalProductHomeTableMaterial i0 i1 i2))
      (paid+1+(n*lambda+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads i0=c.heads i0+Int.ofNat n ∧ out.heads i1=c.heads i1 ∧ out.heads i2=c.heads i2 ∧
    (∀ z,out.tape (i0,z)=c.tape (i0,z)) ∧ (∀ z,out.tape (i1,z)=c.tape (i1,z)) ∧
    (∀ j<n*lambda,out.tape (i2,out.heads i2+Int.ofNat j)=some true) ∧
    out.tape (i2,out.heads i2+Int.ofNat (n*lambda))=some false ∧ out.tape (i2,out.heads i2-1)=none ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → out.heads i=c.heads i) ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid+1+(n*lambda+2),
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalProductHomeTableMaterial i0 i1 i2))
        t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2) :=by
  intro paid out
  let T:=texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 texHierarchyPhysicalUnaryClockCopyTableMaterial
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial i2
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c
  obtain ⟨_bound,done,h0,h1,h2,source0,source1,marks,delimiter,parked,otherTape⟩:=
    texHierarchyPhysicalLiftedUnaryProductMaterial i0 i1 i2 a01 a02 a12 n lambda positive c mode input inputEnd template templateEnd templateHome
  obtain ⟨exterior,first⟩:=texHierarchyPhysicalLiftedUnaryProductProtectedMaterial i0 i1 i2 a01 a02 a12 n lambda c mode
    input inputEnd template templateEnd templateHome
  have early : ∀ j<paid,texHierarchyPhysicalProductHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none:=by
    intro j hj
    unfold texHierarchyPhysicalProductHomeGateMaterial
    rw [ite_eq_right (first j hj)]
  have hit : texHierarchyPhysicalProductHomeGateMaterial mid.state=some 0:=by
    have hitExact : mid.state=3:=done
    rw [hitExact]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHead : next.heads i2=c.heads i2+Int.ofNat (n*lambda):=h2
  have reverseMarks : ∀ j<n*lambda,next.tape (i2,next.heads i2-1-Int.ofNat j)=some true:=by
    intro j hj
    rw [nextHead]
    have below : n*lambda-1-j<n*lambda:=by omega
    have idx : n*lambda-1-j+1+j=n*lambda:=by omega
    have castEq:=congrArg Int.ofNat idx
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at castEq
    have address : c.heads i2+Int.ofNat (n*lambda)-1-Int.ofNat j=
        c.heads i2+Int.ofNat (n*lambda-1-j):=by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [address]
    exact marks (n*lambda-1-j) below
  have sentinel : next.tape (i2,next.heads i2-1-Int.ofNat (n*lambda))=none:=by
    rw [nextHead]
    have address : c.heads i2+Int.ofNat (n*lambda)-1-Int.ofNat (n*lambda)=c.heads i2-1:=by omega
    rw [address]
    exact (exterior (c.heads i2-1) (Or.inl (by omega))).trans outputHome
  obtain ⟨homeDone,homeHead,homeParked,homeTape⟩:=texHierarchyPhysicalUnaryHomeMeasuredMaterial i2 (n*lambda) next rfl reverseMarks sentinel
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalProductHomeGateMaterial c paid (n*lambda+2) 0 early hit
  have finalHead : out.heads i2=c.heads i2:=by
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).heads i2=_
    rw [homeHead,nextHead]
    omega
  refine ⟨?_,?_,?_,finalHead,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
    exact congrArg Sum.inr homeDone
  · rw [actual]
    exact (homeParked i0 a02).trans h0
  · rw [actual]
    exact (homeParked i1 a12).trans h1
  · intro z
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).tape (i0,z)=_
    rw [homeTape]
    exact source0 z
  · intro z
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).tape (i1,z)=_
    rw [homeTape]
    exact source1 z
  · intro j hj
    rw [finalHead,actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).tape (i2,c.heads i2+Int.ofNat j)=_
    rw [homeTape]
    exact marks j hj
  · rw [finalHead,actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).tape (i2,c.heads i2+Int.ofNat (n*lambda))=_
    rw [homeTape]
    exact delimiter
  · rw [finalHead,actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).tape (i2,c.heads i2-1)=_
    rw [homeTape]
    exact (exterior (c.heads i2-1) (Or.inl (by omega))).trans outputHome
  · intro i left middle right
    rw [actual]
    exact (homeParked i right).trans (parked i left middle right)
  · intro i left middle right z
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n*lambda+2) next).tape (i,z)=_
    rw [homeTape]
    exact otherTape i left middle right z
  · intro t ht
    by_cases prior : t≤paid
    · have priorRun:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalProductHomeGateMaterial c t
        (fun j hj=>early j (by omega))
      change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalProductHomeGateMaterial))
        t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2
      rw [priorRun]
      exact Sum.inl_ne_inr
    · let u:=t-(paid+1)
      have count : t=paid+1+u:=by dsimp [u];omega
      have short : u<n*lambda+2:=by dsimp [u];omega
      have phase:=texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalProductHomeGateMaterial c paid u 0 early hit
      have live:=texHierarchyPhysicalUnaryHomeFirstMaterial i2 (n*lambda) next rfl reverseMarks u short
      change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalProductHomeGateMaterial))
        t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2
      rw [count,phase]
      change Sum.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) u next).state≠Sum.inr 2
      rcases live with eq|eq
      · rw [eq]
        intro impossible
        exact (by decide : (0:Fin 4)≠2) (Sum.inr.inj impossible)
      · rw [eq]
        intro impossible
        exact (by decide : (1:Fin 4)≠2) (Sum.inr.inj impossible)

end TwoTapes.Physical.Preparation
