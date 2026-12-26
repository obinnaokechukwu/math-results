module
public import WindowTexOriginalHierarchyPhysicalUnaryToBinaryMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalTwoHeadLiftRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The unary-to-binary terminal is genuinely absorbing in the
actual finite table. Hence a measured prefix ending at live
control zero cannot have reached its terminal earlier. -/
theorem texHierarchyPhysicalBinaryDoneAbsorbsMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (done : c.state=3) (t : Nat):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) t c).state=3 :=by
  induction t generalizing c with
  | zero=>exact done
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial c
    have held : next.state=3:=by
      change (texHierarchyPhysicalBinaryCounterTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)).state=3
      rw [done]
      rfl
    exact ih next held

theorem texHierarchyPhysicalUnaryToBinaryFirstMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ j<n,c.tape (0,c.heads 0+Int.ofNat j)=some true)
    (empty : TexHierarchyPhysicalBinaryWordChartMaterial c [])
    (t : Nat) (before : t<texHierarchyPhysicalBinaryCountPaidMaterial n+1):
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) t c).state≠3 :=by
  intro impossible
  let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial
  let reached:=texHierarchyPrimitiveRunMaterial step t c
  let rest:=texHierarchyPhysicalBinaryCountPaidMaterial n-t
  have sum : texHierarchyPhysicalBinaryCountPaidMaterial n=t+rest:=by dsimp [rest];omega
  have later:=texHierarchyPhysicalBinaryDoneAbsorbsMaterial reached impossible rest
  have same : texHierarchyPrimitiveRunMaterial step (texHierarchyPhysicalBinaryCountPaidMaterial n) c=
      texHierarchyPrimitiveRunMaterial step rest reached:=by
    rw [sum,texHierarchyPrimitiveRunAppendMaterial]
  have live:=(texHierarchyPhysicalUnaryToBinaryPrefixMaterial n c mode input empty).1
  have never : (texHierarchyPrimitiveRunMaterial step (texHierarchyPhysicalBinaryCountPaidMaterial n) c).state=3:=
    (congrArg (fun x=>x.state) same).trans later
  exact (by decide : (0:Fin 5)≠3) (live.symm.trans never)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Actual linear unary-to-binary counter on two designated
physical tapes of the fixed larger clock constructor. All
unrelated tapes and heads are preserved, the input is read-only,
and the physical binary head returns to its initial low-order
position. The terminal firstness is inherited from its true
measured local trace. -/
theorem texHierarchyPhysicalLiftedUnaryToBinaryMaterial {p : Nat}
    (inputHead binaryHead : Fin p) (apart : inputHead≠binaryHead) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ i<n,c.tape (inputHead,c.heads inputHead+Int.ofNat i)=some true)
    (delimiter : c.tape (inputHead,c.heads inputHead+Int.ofNat n)=some false)
    (empty : ∀ i : Nat,c.tape (binaryHead,c.heads binaryHead+Int.ofNat i)=none)
    (sentinel : c.tape (binaryHead,c.heads binaryHead-1)=none):
    let T:=texHierarchyTwoHeadLiftTableMaterial inputHead binaryHead texHierarchyPhysicalBinaryCounterTableMaterial
    let paid:=texHierarchyPhysicalBinaryCountPaidMaterial n+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c
    out.state=3 ∧ out.heads inputHead=c.heads inputHead+Int.ofNat n ∧ out.heads binaryHead=c.heads binaryHead ∧
    (∀ z,out.tape (inputHead,z)=c.tape (inputHead,z)) ∧
    (∀ i : Nat,out.tape (binaryHead,out.heads binaryHead+Int.ofNat i)=(texHierarchyBinaryCountMaterial n)[i]?) ∧
    out.tape (binaryHead,out.heads binaryHead-1)=none ∧
    (∀ i,i≠inputHead → i≠binaryHead → out.heads i=c.heads i) ∧
    (∀ i,i≠inputHead → i≠binaryHead → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧ paid≤5*n+1 ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state≠3) :=by
  intro T paid out
  let seed:=texHierarchyTwoHeadProjectMaterial inputHead binaryHead c
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) paid seed
  have chart : TexHierarchyPhysicalBinaryWordChartMaterial seed []:=by
    refine ⟨?_,sentinel⟩
    intro i
    change c.tape (binaryHead,c.heads binaryHead+Int.ofNat i)=_
    rw [empty i]
    simp
  obtain ⟨done,h0,h1,source,word,_value,bound⟩:=texHierarchyPhysicalUnaryToBinaryMaterial n seed mode input delimiter chart
  have lifted:=texHierarchyTwoHeadLiftRunMaterial inputHead binaryHead apart texHierarchyPhysicalBinaryCounterTableMaterial c paid
  have eq : texHierarchyTwoHeadProjectMaterial inputHead binaryHead out=localOut:=lifted.1
  have stateEq : out.state=localOut.state:=congrArg (fun x=>x.state) eq
  have head0 : out.heads inputHead=localOut.heads 0:=congrArg (fun x=>x.heads 0) eq
  have head1 : out.heads binaryHead=localOut.heads 1:=congrArg (fun x=>x.heads 1) eq
  have tape0 (z : Int) : out.tape (inputHead,z)=localOut.tape (0,z):=congrArg (fun x=>x.tape (0,z)) eq
  have tape1 (z : Int) : out.tape (binaryHead,z)=localOut.tape (1,z):=congrArg (fun x=>x.tape (1,z)) eq
  refine ⟨stateEq.trans done,head0.trans h0,head1.trans h1,?_,?_,?_,lifted.2.1,lifted.2.2,bound,?_⟩
  · intro z
    exact (tape0 z).trans (source z)
  · intro i
    rw [head1,tape1]
    exact word.1 i
  · rw [head1,tape1]
    exact word.2
  · intro t ht premature
    have projection:=(texHierarchyTwoHeadLiftRunMaterial inputHead binaryHead apart texHierarchyPhysicalBinaryCounterTableMaterial c t).1
    have stateAt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) t seed).state:=
      congrArg (fun x=>x.state) projection
    exact texHierarchyPhysicalUnaryToBinaryFirstMaterial n seed mode input chart t ht (stateAt.symm.trans premature)

end TwoTapes.Physical.Preparation
