module
public import WindowTexOriginalHierarchyPhysicalBinaryIncrementWordMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

def texHierarchyPhysicalBinaryCountPaidMaterial (n : Nat):Nat:=
  2*texHierarchyBinaryCarryTotalMaterial n+3*n

/-- The actual fixed unary-to-binary table counts n input marks
on one same physical run. This measured clock uses the actual
sum of binary carries, and the endpoint physically holds the
exact canonical count word with blank tail. -/
theorem texHierarchyPhysicalUnaryToBinaryPrefixMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ j<n,c.tape (0,c.heads 0+Int.ofNat j)=some true)
    (empty : TexHierarchyPhysicalBinaryWordChartMaterial c []):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial)
      (texHierarchyPhysicalBinaryCountPaidMaterial n) c
    out.state=0 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    TexHierarchyPhysicalBinaryWordChartMaterial out (texHierarchyBinaryCountMaterial n) :=by
  induction n with
  | zero=>exact ⟨mode,(Int.add_zero _).symm,rfl,fun _=>rfl,empty⟩
  | succ n ih=>
    intro out
    let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial
    let before:=texHierarchyPrimitiveRunMaterial step (texHierarchyPhysicalBinaryCountPaidMaterial n) c
    obtain ⟨live,h0,h1,source,chart⟩:=ih (fun j hj=>input j (by omega))
    have next : before.tape (0,before.heads 0)=some true:=by rw [h0,source];exact input n (by omega)
    obtain ⟨done,final0,final1,finalSource,finalChart⟩:=texHierarchyPhysicalBinaryIncrementWordMaterial
      (texHierarchyBinaryCountMaterial n) before live next chart
    have paid : texHierarchyPhysicalBinaryCountPaidMaterial (n+1)=texHierarchyPhysicalBinaryCountPaidMaterial n+
        (2*texHierarchyBinaryLowOnesMaterial (texHierarchyBinaryCountMaterial n)+3):=by
      simp only [texHierarchyPhysicalBinaryCountPaidMaterial,texHierarchyBinaryCarryTotalMaterial]
      omega
    have actual : out=texHierarchyPrimitiveRunMaterial step
        (2*texHierarchyBinaryLowOnesMaterial (texHierarchyBinaryCountMaterial n)+3) before:=by
      unfold out before
      rw [paid,texHierarchyPrimitiveRunAppendMaterial]
    rw [actual]
    refine ⟨done,?_,final1.trans h1,?_,finalChart⟩
    · rw [final0,h0]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one]
      omega
    · intro z
      exact (finalSource z).trans (source z)

/-- Actual unary-to-binary construction with its paid terminal
delimiter. Exactly 2*carryTotal(n)+3*n+1 primitive physical ticks
are used; the potential proof gives the unconditional bound
5*n+1. No runtime arithmetic instruction or supplied binary
value is assumed. -/
theorem texHierarchyPhysicalUnaryToBinaryMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (input : ∀ j<n,c.tape (0,c.heads 0+Int.ofNat j)=some true)
    (delimiter : c.tape (0,c.heads 0+Int.ofNat n)=some false)
    (empty : TexHierarchyPhysicalBinaryWordChartMaterial c []):
    let paid:=texHierarchyPhysicalBinaryCountPaidMaterial n+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial) paid c
    out.state=3 ∧ out.heads 0=c.heads 0+Int.ofNat n ∧ out.heads 1=c.heads 1 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧ TexHierarchyPhysicalBinaryWordChartMaterial out (texHierarchyBinaryCountMaterial n) ∧
    texHierarchyBinaryValueMaterial (texHierarchyBinaryCountMaterial n)=n ∧ paid≤5*n+1 :=by
  intro paid out
  let before:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial)
    (texHierarchyPhysicalBinaryCountPaidMaterial n) c
  obtain ⟨live,h0,h1,source,chart⟩:=texHierarchyPhysicalUnaryToBinaryPrefixMaterial n c mode input empty
  have endRead : before.tape (0,before.heads 0)=some false:=by rw [h0,source];exact delimiter
  have row : texHierarchyPhysicalBinaryCounterTableMaterial before.state (texHierarchyOrdinaryScanMaterial before)=
      ⟨3,texHierarchyOrdinaryScanMaterial before,fun _=>.stay⟩:=by rw [live];exact texHierarchyBinaryCounterEndRowMaterial _ endRead
  have done:=texHierarchyOrdinaryEchoMoveStepMaterial _ before 3 _ row
  have reached : out=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalBinaryCounterTableMaterial before:=
    texHierarchyPrimitiveRunLastStepMaterial _ (texHierarchyPhysicalBinaryCountPaidMaterial n) c
  rw [reached,done]
  refine ⟨rfl,?_,?_,source,?_,texHierarchyBinaryCountValueMaterial n,?_⟩
  · change before.heads 0+0=c.heads 0+Int.ofNat n
    rw [Int.add_zero,h0]
  · change before.heads 1+0=c.heads 1
    rw [Int.add_zero,h1]
  · constructor
    · intro i
      change before.tape (1,before.heads 1+0+Int.ofNat i)=_
      rw [Int.add_zero]
      exact chart.1 i
    · change before.tape (1,before.heads 1+0-1)=none
      rw [Int.add_zero]
      exact chart.2
  · have carry:=texHierarchyBinaryCarryTotalBoundMaterial n
    change 2*texHierarchyBinaryCarryTotalMaterial n+3*n+1≤5*n+1
    omega

end TwoTapes.Physical.Preparation
