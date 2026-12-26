module
public import WindowTexOriginalHierarchyPhysicalDiagonalPhaseRunMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalHierarchyPhysicalDiagonalStableMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual chosen D clock+interpreter phase complements
the true actual original machine on its own padded input.
The same single physical nλ clock producer, same input,
and same reached interpreter seed are used; no separate
clocked callback or future interpreter execution is assumed. -/
theorem texHierarchyPhysicalDiagonalPhaseCanonicalMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a) (bits suffix : List Bool)
    (prefixEq : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix)
    (c : TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 4) (Option Bool)) (entry : c.state=0)
    (positive : 0<bits.length)
    (loaded : ∀ i<bits.length,c.tape (0,c.heads 0+Int.ofNat i)=bits[i]?)
    (inputEnd : c.tape (0,c.heads 0+Int.ofNat bits.length)=none)
    (inputHome : c.tape (0,c.heads 0-1)=none)
    (cold : ∀ i,i≠0 → ∀ z,c.tape (i,z)=none)
    (t : Nat) (b : Bool)
    (first : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none)
    (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some b)
    (within : let T:=texHierarchyCanonicalMachineTableMaterial M
      ; let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) bits.length fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)<bits.length*texHierarchyClockLambdaMaterial bits.length):
    let n:=bits.length
    let fuel:=n*texHierarchyClockLambdaMaterial n
    let clockPaid:=texHierarchyPhysicalDiagonalClockPaidMaterial n
    let seed : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalClockControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalClockBankMaterial) clockPaid seed
    let raw:=texHierarchyPhysicalDiagonalActualRigClockRawMaterial mid
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel raw
    let paid:=clockPaid+1+(r.paid+1)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalPhaseTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    out.state=.inr (.inr (!b)) ∧ paid≤500011*fuel+1:=by
  intro n fuel clockPaid seed mid raw r paid out
  have input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)≠none:=by
    intro i hi
    rw [loaded i hi,List.getElem?_eq_getElem hi]
    exact Option.some_ne_none _
  obtain ⟨done,bill,marks,sourceHead,sourceEcho,otherCold⟩:=
    texHierarchyPhysicalDiagonalPhaseRunMaterial n positive c entry input inputEnd inputHome cold
  let rig:=texHierarchyPhysicalDiagonalActualRigRawMaterial mid
  have rigLoaded : ∀ i<bits.length,rig.tape (12,rig.heads 12+Int.ofNat i)=bits[i]?:=by
    intro i hi
    rw [show rig.heads 12=c.heads 0 from sourceHead]
    exact (sourceEcho _).trans (loaded i hi)
  have rigEnd : rig.tape (12,rig.heads 12+Int.ofNat bits.length)=none:=by
    rw [show rig.heads 12=c.heads 0 from sourceHead]
    exact (sourceEcho _).trans inputEnd
  have rigHome : rig.tape (12,rig.heads 12-1)=none:=by
    rw [show rig.heads 12=c.heads 0 from sourceHead]
    exact (sourceEcho _).trans inputHome
  obtain ⟨complement,_short⟩:=texHierarchyPhysicalRigClockedCanonicalMaterial M bits suffix prefixEq rig rfl
    rigLoaded rigEnd rigHome otherCold t b first answer fuel (fun z=>mid.tape (12,z)) (mid.heads 12) marks within
  let localOut:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigClockedTableMaterial)
    (r.paid+1) (texHierarchySameAlphabetClockedPhysicalLiftMaterial raw (fun z=>mid.tape (12,z)) (mid.heads 12))
  have localAnswer : localOut.state=.inr (!b):=complement
  have real : localOut=texHierarchySameAlphabetClockedPhysicalFinishMaterial r.finish (fun z=>mid.tape (12,z))
      (mid.heads 12+Int.ofNat r.paid) (texHierarchyClockVerdictMaterial r.decision):=
    texHierarchySameAlphabetPhysicalClockMeasuredMaterial texHierarchyPhysicalRigUniversalTableMaterial
      texHierarchyPhysicalRigUniversalAnswerMaterial fuel raw (fun z=>mid.tape (12,z)) (mid.heads 12) marks
  have verdict : texHierarchyClockVerdictMaterial r.decision=(!b):=
    Sum.inr.inj ((congrArg (fun x=>x.state) real).symm.trans localAnswer)
  rw [verdict] at done
  exact ⟨done,bill⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- On its own genuinely prefixed input, the literal fixed
26-tape diagonal decider takes the opposite answer to the
actual original two-tape computation, whenever the explicit
physical setup+simulation cost is strictly below its true
nλ clock. The returned language is the same uniform-budget
language defined for all binary inputs. -/
theorem texHierarchyPhysicalDiagonalLanguageOppositeMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a) (bits suffix : List Bool)
    (prefixEq : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix)
    (t : Nat) (b : Bool)
    (first : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none)
    (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some b)
    (within : let T:=texHierarchyCanonicalMachineTableMaterial M
      ; let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
      ; texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) bits.length fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)<bits.length*texHierarchyClockLambdaMaterial bits.length):
    texHierarchyPhysicalDiagonalLanguageMaterial bits=(!b):=by
  let n:=bits.length
  have positive : 0<n:=by
    dsimp [n]
    rw [prefixEq]
    simp
    omega
  let c:=texHierarchyPhysicalDiagonalColdMaterial bits
  let raw : TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 4) (Option Bool):=⟨0,c.heads,c.tape⟩
  have loaded : ∀ i<n,raw.tape (0,raw.heads 0+Int.ofNat i)=bits[i]?:=by
    intro i hi
    change (if (0:Fin 26)=0 ∧ 0≤0+Int.ofNat i then bits[(0+Int.ofNat i).toNat]? else none)=bits[i]?
    rw [Int.zero_add,ite_eq_left ⟨rfl,Int.natCast_nonneg _⟩]
    rfl
  have endMark : raw.tape (0,raw.heads 0+Int.ofNat n)=none:=by
    change (if (0:Fin 26)=0∧0≤0+Int.ofNat n then bits[(0+Int.ofNat n).toNat]? else none)=none
    rw [Int.zero_add,ite_eq_left ⟨rfl,Int.natCast_nonneg _⟩]
    change bits[n]?=none
    exact List.getElem?_eq_none (by dsimp [n];omega)
  have home : raw.tape (0,raw.heads 0-1)=none:=rfl
  have cold : ∀ i,i≠0 → ∀ z,raw.tape (i,z)=none:=by
    intro i hi z
    change (if i=0∧0≤z then bits[z.toNat]? else none)=none
    rw [ite_eq_right (fun h=>hi h.1)]
  let fuel:=n*texHierarchyClockLambdaMaterial n
  let clockPaid:=texHierarchyPhysicalDiagonalClockPaidMaterial n
  let seed : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalClockControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl raw)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalClockBankMaterial) clockPaid seed
  let rigRaw:=texHierarchyPhysicalDiagonalActualRigClockRawMaterial mid
  let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
    (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel rigRaw
  let phasePaid:=clockPaid+1+(r.paid+1)
  let phaseSeed : TexHierarchyOrdinaryConfigurationMaterial 26 TexHierarchyPhysicalDiagonalPhaseControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl seed
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalPhaseTableMaterial) phasePaid phaseSeed
  obtain ⟨done,bill⟩:=texHierarchyPhysicalDiagonalPhaseCanonicalMaterial M bits suffix prefixEq raw rfl positive
    loaded endMark home cold t b first answer within
  have bit0 : c.tape (0,c.heads 0)≠none:=by
    have mark:=loaded 0 positive
    change c.tape (0,c.heads 0+0)=bits[0]? at mark
    rw [Int.add_zero] at mark
    rw [mark,List.getElem?_eq_getElem positive]
    exact Option.some_ne_none _
  have launchRow : texHierarchyPhysicalDiagonalTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inr (.inl (.inl (.inl 0))),texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    change texHierarchyPhysicalDiagonalTableMaterial (.inl 0) (texHierarchyOrdinaryScanMaterial c)=_
    simp [texHierarchyPhysicalDiagonalTableMaterial,texHierarchyOrdinaryScanMaterial,bit0]
  have launch : texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial c=
    texHierarchyOrdinaryRetagMaterial Sum.inr phaseSeed:=texHierarchyOrdinaryEchoRetagStepMaterial _ c _ launchRow
  let step:=texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDiagonalTableMaterial
  let paid:=1+phasePaid
  let out:=texHierarchyPrimitiveRunMaterial step paid c
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=by
    change texHierarchyPrimitiveRunMaterial step (1+phasePaid) c=_
    rw [texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial step phasePaid (step c)=_
    have typedLaunch : step c=texHierarchyOrdinaryRetagMaterial Sum.inr phaseSeed:=launch
    rw [typedLaunch,texHierarchyPhysicalDiagonalPhaseReplayMaterial]
  have outAnswer : texHierarchyPhysicalDiagonalAnswerMaterial out.state=some (!b):=by
    rw [actual]
    change texHierarchyPhysicalDiagonalAnswerMaterial (.inr final.state)=_
    rw [done]; rfl
  let budget:=texHierarchyPhysicalDiagonalBudgetMaterial n
  have withinBudget : paid≤budget:=by
    have bound : phasePaid≤500011*fuel+1:=bill
    change 1+phasePaid≤500012*fuel+2
    omega
  let later:=budget-paid
  have clock : budget=paid+later:=by dsimp [later];omega
  have same : texHierarchyPrimitiveRunMaterial step budget c=out:=by
    rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    exact texHierarchyPhysicalDiagonalVerdictStableMaterial out (!b) outAnswer later
  unfold texHierarchyPhysicalDiagonalLanguageMaterial
  change (texHierarchyPhysicalDiagonalAnswerMaterial (texHierarchyPrimitiveRunMaterial step budget c).state).getD false=(!b)
  rw [same,outAnswer]
  rfl

end TwoTapes.Physical.Preparation
