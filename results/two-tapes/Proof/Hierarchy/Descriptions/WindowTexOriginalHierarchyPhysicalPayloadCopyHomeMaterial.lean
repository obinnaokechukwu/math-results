module
public import WindowTexOriginalHierarchyPhysicalLiftedPayloadCopyFieldMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalPayloadCopyHomeGateMaterial (st : Fin 3):Option (Fin 4):=
  if st=1 then some 0 else none

def texHierarchyPhysicalPayloadCopyHomeTableMaterial {p : Nat} (sourceHead scratchHead : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 3⊕Fin 4) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyTwoHeadLiftTableMaterial sourceHead scratchHead texHierarchyPhysicalUnaryHeaderTableMaterial)
    (texHierarchyPhysicalUnaryHomeTableMaterial scratchHead) texHierarchyPhysicalPayloadCopyHomeGateMaterial

/-- Actual payload field captured into a scratch unary counter
and restored to its first cell. The description head has truly
advanced one field and all other physical tapes are unchanged.
The real paid delimiter, phase seam and physical rewind are
included in this same measured run. -/
theorem texHierarchyPhysicalPayloadCopyHomeMaterial {p : Nat}
    (sourceHead scratchHead : Fin p) (apart : sourceHead≠scratchHead) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0)
    (marks : ∀ i<n,c.tape (sourceHead,c.heads sourceHead+Int.ofNat i)=some true)
    (delimiter : c.tape (sourceHead,c.heads sourceHead+Int.ofNat n)=some false)
    (sentinel : c.tape (scratchHead,c.heads scratchHead-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadCopyHomeTableMaterial sourceHead scratchHead))
      (n+1+1+(n+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads sourceHead=c.heads sourceHead+Int.ofNat (n+1) ∧ out.heads scratchHead=c.heads scratchHead ∧
    (∀ z,out.tape (sourceHead,z)=c.tape (sourceHead,z)) ∧
    (∀ i<n,out.tape (scratchHead,out.heads scratchHead+Int.ofNat i)=some true) ∧
    out.tape (scratchHead,out.heads scratchHead+Int.ofNat n)=some false ∧ out.tape (scratchHead,out.heads scratchHead-1)=none ∧
    (∀ z,z<c.heads scratchHead∨c.heads scratchHead+Int.ofNat n<z → out.tape (scratchHead,z)=c.tape (scratchHead,z)) ∧
    (∀ i,i≠sourceHead → i≠scratchHead → out.heads i=c.heads i) ∧
    (∀ i,i≠sourceHead → i≠scratchHead → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<n+1+1+(n+2),(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPayloadCopyHomeTableMaterial sourceHead scratchHead))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2) :=by
  intro out
  let T:=texHierarchyTwoHeadLiftTableMaterial sourceHead scratchHead texHierarchyPhysicalUnaryHeaderTableMaterial
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial scratchHead
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n+1) c
  obtain ⟨done,h0,h1,source,output,outputEnd,exterior,parked,echo,first⟩:=
    texHierarchyPhysicalLiftedPayloadCopyFieldMaterial sourceHead scratchHead apart n c mode marks delimiter
  have early : ∀ t<n+1,texHierarchyPhysicalPayloadCopyHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have state : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=0:=first t ht
    rw [state]
    rfl
  have hit : texHierarchyPhysicalPayloadCopyHomeGateMaterial mid.state=some 0:=by
    have state : mid.state=1:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have homeBlank : next.tape (scratchHead,c.heads scratchHead-1)=none:=
    (exterior (c.heads scratchHead-1) (Or.inl (by omega))).trans sentinel
  obtain ⟨homeDone,homeHead,homeParked,homeTape,homeFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial scratchHead n (c.heads scratchHead)
    next rfl h1 output homeBlank
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalPayloadCopyHomeGateMaterial c (n+1) (n+2) 0 early hit
  have homeExact : out.heads scratchHead=c.heads scratchHead:=by
    rw [actual]
    exact homeHead
  refine ⟨?_,?_,homeExact,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual]
    exact congrArg Sum.inr homeDone
  · rw [actual]
    exact (homeParked sourceHead apart).trans h0
  · intro z
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next).tape (sourceHead,z)=_
    rw [homeTape]
    exact source z
  · intro i hi
    rw [homeExact,actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next).tape (scratchHead,c.heads scratchHead+Int.ofNat i)=_
    rw [homeTape]
    exact output i hi
  · rw [homeExact,actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next).tape (scratchHead,c.heads scratchHead+Int.ofNat n)=_
    rw [homeTape]
    exact outputEnd
  · rw [homeExact,actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next).tape (scratchHead,c.heads scratchHead-1)=_
    rw [homeTape]
    exact homeBlank
  · intro z outside
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next).tape (scratchHead,z)=_
    rw [homeTape]
    exact exterior z outside
  · intro i left right
    rw [actual]
    exact (homeParked i right).trans (parked i left right)
  · intro i left right z
    rw [actual]
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (n+2) next).tape (i,z)=_
    rw [homeTape]
    exact echo i left right z
  · intro t ht premature
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalPayloadCopyHomeGateMaterial c (n+1) (n+2) 0 early hit
      (fun st=>st=2) (fun j hj=>homeFirst j hj) t ht) ⟨2,premature,rfl⟩

end TwoTapes.Physical.Preparation
