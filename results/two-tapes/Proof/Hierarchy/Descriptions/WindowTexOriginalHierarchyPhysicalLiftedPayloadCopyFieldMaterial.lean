module
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual unary payload field copy from the description head to
one designated scratch tape of the fixed larger interpreter.
The source is read-only, the scratch template is truly authored
including its paid zero delimiter, and all unrelated tapes and
heads remain held. -/
theorem texHierarchyPhysicalLiftedPayloadCopyFieldMaterial {p : Nat}
    (sourceHead scratchHead : Fin p) (apart : sourceHead≠scratchHead) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0)
    (marks : ∀ i<n,c.tape (sourceHead,c.heads sourceHead+Int.ofNat i)=some true)
    (delimiter : c.tape (sourceHead,c.heads sourceHead+Int.ofNat n)=some false):
    let T:=texHierarchyTwoHeadLiftTableMaterial sourceHead scratchHead texHierarchyPhysicalUnaryHeaderTableMaterial
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n+1) c
    out.state=1 ∧ out.heads sourceHead=c.heads sourceHead+Int.ofNat (n+1) ∧
    out.heads scratchHead=c.heads scratchHead+Int.ofNat n ∧
    (∀ z,out.tape (sourceHead,z)=c.tape (sourceHead,z)) ∧
    (∀ i<n,out.tape (scratchHead,c.heads scratchHead+Int.ofNat i)=some true) ∧
    out.tape (scratchHead,c.heads scratchHead+Int.ofNat n)=some false ∧
    (∀ z,z<c.heads scratchHead∨c.heads scratchHead+Int.ofNat n<z → out.tape (scratchHead,z)=c.tape (scratchHead,z)) ∧
    (∀ i,i≠sourceHead → i≠scratchHead → out.heads i=c.heads i) ∧
    (∀ i,i≠sourceHead → i≠scratchHead → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<n+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=0) :=by
  intro T out
  let seed:=texHierarchyTwoHeadProjectMaterial sourceHead scratchHead c
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) (n+1) seed
  obtain ⟨done,h0,h1,source,output,last,exterior⟩:=texHierarchyPhysicalUnaryHeaderMeasuredMaterial n seed mode marks delimiter
  have lifted:=texHierarchyTwoHeadLiftRunMaterial sourceHead scratchHead apart texHierarchyPhysicalUnaryHeaderTableMaterial c (n+1)
  have eq : texHierarchyTwoHeadProjectMaterial sourceHead scratchHead out=localOut:=lifted.1
  have stateEq : out.state=localOut.state:=congrArg (fun x=>x.state) eq
  have head0 : out.heads sourceHead=localOut.heads 0:=congrArg (fun x=>x.heads 0) eq
  have head1 : out.heads scratchHead=localOut.heads 1:=congrArg (fun x=>x.heads 1) eq
  have tape0 (z : Int) : out.tape (sourceHead,z)=localOut.tape (0,z):=congrArg (fun x=>x.tape (0,z)) eq
  have tape1 (z : Int) : out.tape (scratchHead,z)=localOut.tape (1,z):=congrArg (fun x=>x.tape (1,z)) eq
  refine ⟨stateEq.trans done,head0.trans h0,head1.trans h1,?_,?_,?_,?_,lifted.2.1,lifted.2.2,?_⟩
  · intro z
    exact (tape0 z).trans (source z)
  · intro i hi
    exact (tape1 (c.heads scratchHead+Int.ofNat i)).trans (output i hi)
  · exact (tape1 (c.heads scratchHead+Int.ofNat n)).trans last
  · intro z outside
    exact (tape1 z).trans (exterior z outside)
  · intro t ht
    have priorRun:=(texHierarchyPhysicalUnaryHeaderPrefixMaterial t seed mode (fun i hi=>marks i (by omega))).1
    have projection:=(texHierarchyTwoHeadLiftRunMaterial sourceHead scratchHead apart texHierarchyPhysicalUnaryHeaderTableMaterial c t).1
    have stateAt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalUnaryHeaderTableMaterial) t seed).state:=
      congrArg (fun x=>x.state) projection
    exact stateAt.trans priorRun

end TwoTapes.Physical.Preparation
