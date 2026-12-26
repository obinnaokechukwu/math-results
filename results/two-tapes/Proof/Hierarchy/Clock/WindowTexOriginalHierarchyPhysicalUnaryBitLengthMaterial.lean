module
public import WindowTexOriginalHierarchyPhysicalLiftedUnaryToBinaryMaterial
public import WindowTexOriginalHierarchyPhysicalCountBitsHomeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalUnaryBitLengthGateMaterial (st : Fin 5):Option (Fin 2⊕Fin 4):=
  if st=3 then some (.inl 0) else none

def texHierarchyPhysicalUnaryBitLengthTableMaterial {p : Nat} (input binary output : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 5⊕(Fin 2⊕Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyTwoHeadLiftTableMaterial input binary texHierarchyPhysicalBinaryCounterTableMaterial)
    (texHierarchyPhysicalCountBitsHomeTableMaterial binary output) texHierarchyPhysicalUnaryBitLengthGateMaterial

/-- Actual unary n to actual unary bits(n), using one genuine
binary scratch tape. Both stages are the literal measured
physical counters, with an explicit seam. The output is
returned to its original leftmost cell and the input tape
remains byte-identical. This same microprogram works for
n→J and J→V. -/
theorem texHierarchyPhysicalUnaryBitLengthMaterial {p : Nat}
    (input binary output : Fin p) (a01 : input≠binary) (a02 : input≠output) (a12 : binary≠output)
    (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 5) (Option Bool)) (mode : c.state=0)
    (marks : ∀ i<n,c.tape (input,c.heads input+Int.ofNat i)=some true)
    (delimiter : c.tape (input,c.heads input+Int.ofNat n)=some false)
    (empty : ∀ i : Nat,c.tape (binary,c.heads binary+Int.ofNat i)=none)
    (binaryHome : c.tape (binary,c.heads binary-1)=none)
    (outputHome : c.tape (output,c.heads output-1)=none):
    let bits:=1+n.log2
    let binaryPaid:=texHierarchyPhysicalBinaryCountPaidMaterial n+1
    let bitsPaid:=bits+1+1+(bits+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryBitLengthTableMaterial input binary output))
      (binaryPaid+1+bitsPaid) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr 2) ∧ out.heads input=c.heads input+Int.ofNat n ∧ out.heads output=c.heads output ∧
    (∀ z,out.tape (input,z)=c.tape (input,z)) ∧
    (∀ i<bits,out.tape (output,out.heads output+Int.ofNat i)=some true) ∧
    out.tape (output,out.heads output+Int.ofNat bits)=some false ∧ out.tape (output,out.heads output-1)=none ∧
    (∀ i,i≠input → i≠binary → i≠output → out.heads i=c.heads i) ∧
    (∀ i,i≠input → i≠binary → i≠output → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<binaryPaid+1+bitsPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryBitLengthTableMaterial input binary output))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr 2)) :=by
  intro bits binaryPaid bitsPaid out
  let T:=texHierarchyTwoHeadLiftTableMaterial input binary texHierarchyPhysicalBinaryCounterTableMaterial
  let U:=texHierarchyPhysicalCountBitsHomeTableMaterial binary output
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) binaryPaid c
  obtain ⟨done,h0,_h1,source,word,_home,parked,echo,_bound,first⟩:=
    texHierarchyPhysicalLiftedUnaryToBinaryMaterial input binary a01 n c mode marks delimiter empty binaryHome
  have early : ∀ t<binaryPaid,texHierarchyPhysicalUnaryBitLengthGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠3:=first t ht
    unfold texHierarchyPhysicalUnaryBitLengthGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalUnaryBitLengthGateMaterial mid.state=some (.inl 0):=by
    have state : mid.state=3:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 2) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have parkedOut : next.heads output=c.heads output:=parked output (Ne.symm a02) (Ne.symm a12)
  have outputBlank : next.tape (output,next.heads output-1)=none:=by
    rw [parkedOut]
    exact (echo output (Ne.symm a02) (Ne.symm a12) _).trans outputHome
  obtain ⟨endMode,_endBinary,endOut,_binaryRead,endMarks,endDelimiter,endHome,endParked,endTape,endFirst⟩:=
    texHierarchyPhysicalCountBitsHomeMaterial binary output a12 n positive next rfl word outputBlank
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) bitsPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalUnaryBitLengthGateMaterial c binaryPaid bitsPaid (.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,(endParked input a01 a02).trans h0,endOut.trans parkedOut,?_,endMarks,endDelimiter,endHome,?_,?_,?_⟩
  · intro z
    exact (endTape input a01 a02 z).trans (source z)
  · intro i notInput notBinary notOutput
    exact (endParked i notBinary notOutput).trans (parked i notInput notBinary)
  · intro i notInput notBinary notOutput z
    exact (endTape i notBinary notOutput z).trans (echo i notInput notBinary z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalUnaryBitLengthGateMaterial c binaryPaid bitsPaid
      (.inl 0) early hit (fun q=>q=.inr 2) (fun j hj=>endFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
