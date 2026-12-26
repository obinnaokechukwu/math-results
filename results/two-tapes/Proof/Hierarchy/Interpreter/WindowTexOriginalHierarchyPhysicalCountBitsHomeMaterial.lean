module
public import WindowTexOriginalHierarchyPhysicalLiftedCountBitsMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalCountBitsHomeGateMaterial (st : Fin 2):Option (Fin 4):=
  if st=1 then some 0 else none

def texHierarchyPhysicalCountBitsHomeTableMaterial {p : Nat} (binaryHead outHead : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 2⊕Fin 4) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyTwoHeadLiftTableMaterial binaryHead outHead texHierarchyPhysicalBinaryLengthTableMaterial)
    (texHierarchyPhysicalUnaryHomeTableMaterial outHead) texHierarchyPhysicalCountBitsHomeGateMaterial

/-- Actual physical bit-length unary template at its first cell,
from the physically stored exact binary count. The complete
measured write (including its delimiter) and actual return
(including its blank sentinel bounce) are both paid. -/
theorem texHierarchyPhysicalCountBitsHomeMaterial {p : Nat}
    (binaryHead outHead : Fin p) (apart : binaryHead≠outHead) (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Option Bool))
    (mode : c.state=0)
    (word : ∀ i : Nat,c.tape (binaryHead,c.heads binaryHead+Int.ofNat i)=(texHierarchyBinaryCountMaterial n)[i]?)
    (sentinel : c.tape (outHead,c.heads outHead-1)=none):
    let bits:=1+n.log2
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalCountBitsHomeTableMaterial binaryHead outHead))
      (bits+1+1+(bits+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads binaryHead=c.heads binaryHead+Int.ofNat bits ∧ out.heads outHead=c.heads outHead ∧
    (∀ z,out.tape (binaryHead,z)=c.tape (binaryHead,z)) ∧
    (∀ i<bits,out.tape (outHead,out.heads outHead+Int.ofNat i)=some true) ∧
    out.tape (outHead,out.heads outHead+Int.ofNat bits)=some false ∧ out.tape (outHead,out.heads outHead-1)=none ∧
    (∀ i,i≠binaryHead → i≠outHead → out.heads i=c.heads i) ∧
    (∀ i,i≠binaryHead → i≠outHead → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<bits+1+1+(bits+2),(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalCountBitsHomeTableMaterial binaryHead outHead))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2) :=by
  intro bits out
  let T:=texHierarchyTwoHeadLiftTableMaterial binaryHead outHead texHierarchyPhysicalBinaryLengthTableMaterial
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial outHead
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (bits+1) c
  obtain ⟨done,h0,h1,source,marks,last,home,parked,echo,first⟩:=texHierarchyPhysicalLiftedCountBitsMaterial binaryHead outHead apart n positive c mode word sentinel
  have early : ∀ t<bits+1,texHierarchyPhysicalCountBitsHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have state : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=0:=first t ht
    rw [state]
    rfl
  have hit : texHierarchyPhysicalCountBitsHomeGateMaterial mid.state=some 0:=by
    have state : mid.state=1:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  obtain ⟨homeDone,homeHead,homeParked,homeTape,homeFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial outHead bits (c.heads outHead)
    next rfl h1 marks home
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalCountBitsHomeGateMaterial c (bits+1) (bits+2) 0 early hit
  rw [actual]
  refine ⟨congrArg Sum.inr homeDone,(homeParked binaryHead apart).trans h0,homeHead,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact (congrFun homeTape (binaryHead,z)).trans (source z)
  · intro i hi
    have head : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).heads outHead=c.heads outHead:=homeHead
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).tape
      (outHead,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).heads outHead+Int.ofNat i)=some true
    rw [head,homeTape]
    exact marks i hi
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).tape
      (outHead,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).heads outHead+Int.ofNat bits)=some false
    rw [homeHead,homeTape]
    exact last
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).tape
      (outHead,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (bits+2) next).heads outHead-1)=none
    rw [homeHead,homeTape]
    exact home
  · intro i left right
    exact (homeParked i right).trans (parked i left right)
  · intro i left right z
    exact (congrFun homeTape (i,z)).trans (echo i left right z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalCountBitsHomeGateMaterial c (bits+1) (bits+2) 0
      early hit (fun q=>q=2) (fun j hj=>homeFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
