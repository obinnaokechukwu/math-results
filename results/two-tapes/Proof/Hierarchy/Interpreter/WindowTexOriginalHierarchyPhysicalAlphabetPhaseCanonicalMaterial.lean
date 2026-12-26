module
public import WindowTexOriginalHierarchyPhysicalAlphabetPhaseRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The same actual constructed clock and the same actual
fixed physical interpreter complement a valid prefixed
two-tape computation whenever its genuine measured cost
fits within the constructible clock. -/
theorem texHierarchyPhysicalAlphabetPhaseCanonicalMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a) (bits suffix : List Bool)
    (prefixEq : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 4) (TexHierarchyPhysicalClockAlphabetMaterial Γ)) (entry : c.state=0)
    (positive : 0<bits.length) (atLeast : bits.length≤g bits.length)
    (loaded : ∀ i<bits.length,(c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat i)).2.2=bits[i]?)
    (inputEnd : (c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat bits.length)).2.2=none)
    (inputHome : (c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)-1)).2.2=none)
    (cold : ∀ i,i≠texHierarchyPhysicalAlphabetInputSourceMaterial p → ∀ z,(c.tape (i,z)).2.2=none)
    (fresh : ∀ i z,(c.tape (i,z)).2.1=false)
    (blankChart : ∀ i:Fin (p+14),i.val<p → ∀ z,(c.tape (i,z)).1=C.blank)
    (t : Nat) (b : Bool)
    (first : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none)
    (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some b)
    (within : let T:=texHierarchyCanonicalMachineTableMaterial M
      ; let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) bits.length fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)<g bits.length):
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl c:
        TexHierarchyOrdinaryConfigurationMaterial (p+14) TexHierarchyPhysicalAlphabetPrepControlMaterial (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    ∃ paid≤(C.constant+15)*g bits.length,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalAlphabetPhaseMaterial g gp C)) paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state=
        .inr (.inr (!b)):=by
  intro seed
  let n:=bits.length
  let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
  have input : ∀ i<n,(c.tape (source,c.heads source+Int.ofNat i)).2.2≠none:=by
    intro i hi
    rw [loaded i hi,List.getElem?_eq_getElem hi]
    exact Option.some_ne_none _
  obtain ⟨cut,_clockBill,done,bill,marks,sourceHead,sourceEcho,otherCold⟩:=
    texHierarchyPhysicalAlphabetPhaseRunMaterial g gp C n positive atLeast c entry input inputEnd cold fresh blankChart
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
    (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C)) cut seed
  let clock:=Fin.castAdd 14 C.output
  let projected:=texHierarchyOrdinaryFieldProjectMaterial (texHierarchyPhysicalClockRigGetMaterial C.mark clock) mid
  let raw:=texHierarchyPhysicalConstructibleRigClockRawMaterial C.output projected
  let rig:=texHierarchyPhysicalConstructibleRigRawMaterial C.output projected
  have rigLoaded : ∀ i<n,rig.tape (12,rig.heads 12+Int.ofNat i)=bits[i]?:=by
    intro i hi
    rw [show rig.heads 12=c.heads source from sourceHead]
    exact (sourceEcho _).trans (loaded i hi)
  have rigEnd : rig.tape (12,rig.heads 12+Int.ofNat n)=none:=by
    rw [show rig.heads 12=c.heads source from sourceHead]
    exact (sourceEcho _).trans inputEnd
  have rigHome : rig.tape (12,rig.heads 12-1)=none:=by
    rw [show rig.heads 12=c.heads source from sourceHead]
    exact (sourceEcho _).trans inputHome
  let fuel:=g n
  obtain ⟨complement,_short⟩:=texHierarchyPhysicalRigClockedCanonicalMaterial M bits suffix prefixEq rig rfl
    rigLoaded rigEnd rigHome otherCold t b first answer fuel (fun z=>projected.tape (clock,z)) (projected.heads clock) marks within
  let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
    (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel raw
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigClockedTableMaterial)
    (r.paid+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial raw (fun z=>projected.tape (clock,z)) (projected.heads clock))
  have localAnswer : localOut.state=.inr (!b):=complement
  have real : localOut=texHierarchySameAlphabetClockedPhysicalFinishMaterial r.finish (fun z=>projected.tape (clock,z))
      (projected.heads clock+Int.ofNat r.paid) (texHierarchyClockVerdictMaterial r.decision):=
    texHierarchySameAlphabetPhysicalClockMeasuredMaterial texHierarchyPhysicalRigUniversalTableMaterial
      texHierarchyPhysicalRigUniversalAnswerMaterial fuel raw (fun z=>projected.tape (clock,z)) (projected.heads clock) marks
  have verdict : texHierarchyClockVerdictMaterial r.decision=(!b):=
    Sum.inr.inj ((congrArg (fun x=>x.state) real).symm.trans localAnswer)
  let paid:=cut+1+(r.paid+1)
  refine ⟨paid,bill,?_⟩
  exact done.trans (congrArg (fun j=>Sum.inr (Sum.inr j)) verdict)

end TwoTapes.Physical.Preparation
