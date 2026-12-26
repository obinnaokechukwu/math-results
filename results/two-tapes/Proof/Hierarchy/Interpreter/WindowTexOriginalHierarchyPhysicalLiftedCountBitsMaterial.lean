module
public import WindowTexOriginalHierarchyBinaryBitLengthMaterial
public import WindowTexOriginalHierarchyPhysicalBinaryLengthMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Read the physically stored actual binary count of a positive
n and generate its integer bit-length unary template. The
claimed length is the manuscript's 1+log2(n), and the measured
physical clock is exactly that length plus its delimiter row. -/
theorem texHierarchyPhysicalCountBitsMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 2) (Option Bool))
    (mode : c.state=0)
    (word : ∀ i : Nat,c.tape (0,c.heads 0+Int.ofNat i)=(texHierarchyBinaryCountMaterial n)[i]?):
    let bits:=1+n.log2
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) (bits+1) c
    out.state=1 ∧ out.heads 0=c.heads 0+Int.ofNat bits ∧ out.heads 1=c.heads 1+Int.ofNat bits ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i<bits,out.tape (1,c.heads 1+Int.ofNat i)=some true) ∧
    out.tape (1,c.heads 1+Int.ofNat bits)=some false ∧
    (∀ z,z<c.heads 1∨c.heads 1+Int.ofNat bits<z → out.tape (1,z)=c.tape (1,z)) :=by
  intro bits out
  have length : (texHierarchyBinaryCountMaterial n).length=bits:=texHierarchyBinaryCountBitsMaterial n positive
  have digits : ∀ i<bits,∃ b,c.tape (0,c.heads 0+Int.ofNat i)=some b:=by
    intro i hi
    have inside : i<(texHierarchyBinaryCountMaterial n).length:=by rw [length];exact hi
    rw [word i,List.getElem?_eq_getElem inside]
    exact ⟨_,rfl⟩
  have blank : c.tape (0,c.heads 0+Int.ofNat bits)=none:=by
    rw [word bits]
    exact List.getElem?_eq_none (by rw [length];exact Nat.le_refl _)
  exact texHierarchyPhysicalBinaryLengthMeasuredMaterial bits c mode digits blank

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- The actual bits(n) unary template writer on two designated
physical tapes. Its source is the genuine binary word physically
authored by the unary-to-binary counter. All other tapes and
heads are preserved, and the output's independent left sentinel
is retained by the actual output exterior. -/
theorem texHierarchyPhysicalLiftedCountBitsMaterial {p : Nat}
    (binaryHead outHead : Fin p) (apart : binaryHead≠outHead) (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Option Bool))
    (mode : c.state=0)
    (word : ∀ i : Nat,c.tape (binaryHead,c.heads binaryHead+Int.ofNat i)=(texHierarchyBinaryCountMaterial n)[i]?)
    (sentinel : c.tape (outHead,c.heads outHead-1)=none):
    let T:=texHierarchyTwoHeadLiftTableMaterial binaryHead outHead texHierarchyPhysicalBinaryLengthTableMaterial
    let bits:=1+n.log2
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (bits+1) c
    out.state=1 ∧ out.heads binaryHead=c.heads binaryHead+Int.ofNat bits ∧ out.heads outHead=c.heads outHead+Int.ofNat bits ∧
    (∀ z,out.tape (binaryHead,z)=c.tape (binaryHead,z)) ∧
    (∀ i<bits,out.tape (outHead,c.heads outHead+Int.ofNat i)=some true) ∧
    out.tape (outHead,c.heads outHead+Int.ofNat bits)=some false ∧ out.tape (outHead,c.heads outHead-1)=none ∧
    (∀ i,i≠binaryHead → i≠outHead → out.heads i=c.heads i) ∧
    (∀ i,i≠binaryHead → i≠outHead → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<bits+1,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=0) :=by
  intro T bits out
  let seed:=texHierarchyTwoHeadProjectMaterial binaryHead outHead c
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) (bits+1) seed
  obtain ⟨done,h0,h1,source,marks,last,exterior⟩:=texHierarchyPhysicalCountBitsMaterial n positive seed mode word
  have lifted:=texHierarchyTwoHeadLiftRunMaterial binaryHead outHead apart texHierarchyPhysicalBinaryLengthTableMaterial c (bits+1)
  have eq : texHierarchyTwoHeadProjectMaterial binaryHead outHead out=localOut:=lifted.1
  have stateEq : out.state=localOut.state:=congrArg (fun x=>x.state) eq
  have head0 : out.heads binaryHead=localOut.heads 0:=congrArg (fun x=>x.heads 0) eq
  have head1 : out.heads outHead=localOut.heads 1:=congrArg (fun x=>x.heads 1) eq
  have tape0 (z : Int) : out.tape (binaryHead,z)=localOut.tape (0,z):=congrArg (fun x=>x.tape (0,z)) eq
  have tape1 (z : Int) : out.tape (outHead,z)=localOut.tape (1,z):=congrArg (fun x=>x.tape (1,z)) eq
  refine ⟨stateEq.trans done,head0.trans h0,head1.trans h1,?_,?_,?_,?_,lifted.2.1,lifted.2.2,?_⟩
  · intro z
    exact (tape0 z).trans (source z)
  · intro i hi
    exact (tape1 (c.heads outHead+Int.ofNat i)).trans (marks i hi)
  · exact (tape1 _).trans last
  · have outside : c.heads outHead-1<seed.heads 1:=by
      change c.heads outHead-1<c.heads outHead
      omega
    exact (tape1 _).trans ((exterior _ (Or.inl outside)).trans sentinel)
  · intro t ht
    have length : (texHierarchyBinaryCountMaterial n).length=bits:=texHierarchyBinaryCountBitsMaterial n positive
    have digits : ∀ i<t,∃ b,seed.tape (0,seed.heads 0+Int.ofNat i)=some b:=by
      intro i hi
      have inside : i<(texHierarchyBinaryCountMaterial n).length:=by rw [length];omega
      change ∃ b,c.tape (binaryHead,c.heads binaryHead+Int.ofNat i)=some b
      rw [word i,List.getElem?_eq_getElem inside]
      exact ⟨_,rfl⟩
    have old:=(texHierarchyPhysicalBinaryLengthPrefixMaterial t seed mode digits).1
    have projection:=(texHierarchyTwoHeadLiftRunMaterial binaryHead outHead apart texHierarchyPhysicalBinaryLengthTableMaterial c t).1
    have stateAt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryLengthTableMaterial) t seed).state:=
      congrArg (fun x=>x.state) projection
    exact stateAt.trans old

end TwoTapes.Physical.Preparation
