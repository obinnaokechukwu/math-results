module
public import WindowTexOriginalHierarchyPhysicalCanonicalColdRigRunMaterial
public import WindowTexOriginalHierarchyPhysicalSameAlphabetClockMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalRigColdModeMaterial : TexHierarchyPhysicalRigUniversalControlMaterial :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl 0)))))))

def texHierarchyPhysicalRigClockedTableMaterial :=
  texHierarchySameAlphabetClockedPhysicalTableMaterial texHierarchyPhysicalRigUniversalTableMaterial texHierarchyPhysicalRigUniversalAnswerMaterial

/-- Every arbitrary physical input/description is limited by
the real unary budget while parsing, validating, loading,
and simulating. Even nonhalting or malformed descriptions
must return a finite verdict in at most fuel+1 actual rows.
Validation reject controls cannot enter a subsequent bank. -/
theorem texHierarchyPhysicalRigClockedTotalMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool))
    (_entry : c.state=0) (fuel : Nat) (marks : Int → Option Bool) (head : Int)
    (chart : ∀ i≤fuel,marks (head+Int.ofNat i)=some (decide (i<fuel))):
    let raw : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigUniversalControlMaterial (Option Bool):=⟨texHierarchyPhysicalRigColdModeMaterial,c.heads,c.tape⟩
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel raw
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigClockedTableMaterial)
      (r.paid+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial raw marks head)
    out.state=.inr (texHierarchyClockVerdictMaterial r.decision) ∧ r.paid+1≤fuel+1:=by
  intro raw r out
  obtain ⟨bill,actual⟩:=texHierarchySameAlphabetPhysicalClockMeasuredBoundMaterial texHierarchyPhysicalRigUniversalTableMaterial
    texHierarchyPhysicalRigUniversalAnswerMaterial fuel raw marks head chart
  exact ⟨congrArg (fun x=>x.state) actual,bill⟩

/-- Clocked physical rig complements the actual original
machine on the full padded binary input whenever its true
fixed-description initialization+simulation tariff fits
strictly inside fuel. The very same fixed finite controller
is used for all descriptions and all input lengths. -/
theorem texHierarchyPhysicalRigClockedCanonicalMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a) (bits suffix : List Bool)
    (prefixEq : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool)) (entry : c.state=0)
    (loaded : ∀ i<bits.length,c.tape (12,c.heads 12+Int.ofNat i)=bits[i]?)
    (sourceEnd : c.tape (12,c.heads 12+Int.ofNat bits.length)=none)
    (sourceHome : c.tape (12,c.heads 12-1)=none)
    (cold : ∀ i,i≠12 → ∀ z,c.tape (i,z)=none)
    (t : Nat) (b : Bool)
    (first : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none)
    (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some b)
    (fuel : Nat) (marks : Int → Option Bool) (head : Int)
    (chart : ∀ i≤fuel,marks (head+Int.ofNat i)=some (decide (i<fuel)))
    (within : let T:=texHierarchyCanonicalMachineTableMaterial M
      ; let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) bits.length fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)<fuel):
    let raw : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigUniversalControlMaterial (Option Bool):=⟨texHierarchyPhysicalRigColdModeMaterial,c.heads,c.tape⟩
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel raw
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigClockedTableMaterial)
      (r.paid+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial raw marks head)
    out.state=.inr (!b) ∧ r.paid+1≤fuel:=by
  intro raw r out
  let T:=texHierarchyCanonicalMachineTableMaterial M
  let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
  let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
  let m:=a+3+1+payload.length
  let setup:=texHierarchyPhysicalRigSetupPaidMaterial (a+3) m bits.length fields
  let x:=texHierarchyPhysicalCanonicalColdConfigurationMaterial (q+3) (a+3) (by omega) (by omega) bits
  let paid:=setup+1+texHierarchyPhysicalHaltAwareRunPaidMaterial T (t+2) x
  let descSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigDescriptionControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
  let initSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigInitializeControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl descSeed))
  let runSeed : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigUniversalControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl initSeed
  have seedEq : runSeed=raw:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · dsimp [runSeed,initSeed,descSeed,raw,texHierarchyOrdinaryRetagMaterial,texHierarchyPhysicalRigColdModeMaterial]
      rw [entry]
    · rfl
    · rfl
  obtain ⟨actual,earlier,bill⟩:=texHierarchyPhysicalCanonicalColdRigRunMaterial M bits suffix prefixEq c entry
    loaded sourceEnd sourceHome cold t b first answer
  have done : texHierarchyPhysicalRigUniversalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) paid raw).state=some b:=by
    rw [←seedEq];exact actual
  have prev : ∀ i<paid,texHierarchyPhysicalRigUniversalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) i raw).state=none:=by
    intro i hi;rw [←seedEq];exact earlier i hi
  have short : paid<fuel:=Nat.lt_of_le_of_lt bill within
  have clock:=texHierarchyPrimitiveClockFirstDecisionMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
    (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) paid fuel raw b short done prev
  have physical:=texHierarchySameAlphabetPhysicalClockMeasuredMaterial texHierarchyPhysicalRigUniversalTableMaterial
    texHierarchyPhysicalRigUniversalAnswerMaterial fuel raw marks head chart
  have rEq : r=⟨texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) paid raw,paid,some b⟩:=clock
  have actualOut : out=texHierarchySameAlphabetClockedPhysicalFinishMaterial r.finish marks (head+Int.ofNat r.paid) (texHierarchyClockVerdictMaterial r.decision):=physical
  rw [actualOut,rEq]
  exact ⟨rfl,Nat.succ_le_of_lt short⟩

end TwoTapes.Physical.Preparation
