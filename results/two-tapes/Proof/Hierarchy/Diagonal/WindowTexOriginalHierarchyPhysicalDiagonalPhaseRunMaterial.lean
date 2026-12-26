module
public import WindowTexOriginalHierarchyPhysicalDiagonalClockMountedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The raw interpreter projection from the actual clock-ready
configuration. Clock is not a supplied new tape; it remains
physical tape 12, and the actual original input is tape 0. -/
def texHierarchyPhysicalDiagonalActualRigRawMaterial {Q : Type}
    (mid : TexHierarchyOrdinaryConfigurationMaterial 26 Q (Option Bool)):
    TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool):=
  ⟨0,fun i=>mid.heads (texHierarchyPhysicalDiagonalRigPutMaterial i.castSucc),
    fun z=>mid.tape (texHierarchyPhysicalDiagonalRigPutMaterial z.1.castSucc,z.2)⟩

def texHierarchyPhysicalDiagonalActualRigClockRawMaterial {Q : Type}
    (mid : TexHierarchyOrdinaryConfigurationMaterial 26 Q (Option Bool)):
    TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigUniversalControlMaterial (Option Bool):=
  ⟨texHierarchyPhysicalRigColdModeMaterial,(texHierarchyPhysicalDiagonalActualRigRawMaterial mid).heads,
    (texHierarchyPhysicalDiagonalActualRigRawMaterial mid).tape⟩

theorem texHierarchyPhysicalDiagonalRigProjectionMaterial {Q : Type}
    (mid : TexHierarchyOrdinaryConfigurationMaterial 26 Q (Option Bool)):
    texHierarchyPhysicalIndexedProjectMaterial texHierarchyPhysicalDiagonalRigPutMaterial
      (⟨.inl texHierarchyPhysicalRigColdModeMaterial,mid.heads,mid.tape⟩:
        TexHierarchyOrdinaryConfigurationMaterial 26 (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool) (Option Bool))=
    texHierarchySameAlphabetClockedPhysicalLiftMaterial (texHierarchyPhysicalDiagonalActualRigClockRawMaterial mid)
      (fun z=>mid.tape (12,z)) (mid.heads 12):=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · simp only [texHierarchyPhysicalIndexedProjectMaterial,texHierarchySameAlphabetClockedPhysicalLiftMaterial,
        texHierarchyPhysicalDiagonalActualRigClockRawMaterial,texHierarchyPhysicalDiagonalActualRigRawMaterial,Fin.lastCases_castSucc]
  · funext z
    rcases z with ⟨i,z⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · simp only [texHierarchyPhysicalIndexedProjectMaterial,texHierarchySameAlphabetClockedPhysicalLiftMaterial,
        texHierarchyPhysicalDiagonalActualRigClockRawMaterial,texHierarchyPhysicalDiagonalActualRigRawMaterial,Fin.lastCases_castSucc]

/-- Whole actual physical clock+interpreter phase, for EVERY
nonempty binary input, whether its description is malformed,
valid/nonhalting, or valid/halting. The generation is the
measured nλ producer on the fixed physical chart; the same
clock tape is used by every physical initialization and
interpreter instruction. -/
theorem texHierarchyPhysicalDiagonalPhaseRunMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 26 (Fin 4) (Option Bool)) (entry : c.state=0)
    (input : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)≠none)
    (inputEnd : c.tape (0,c.heads 0+Int.ofNat n)=none)
    (inputHome : c.tape (0,c.heads 0-1)=none)
    (cold : ∀ i,i≠0 → ∀ z,c.tape (i,z)=none):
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
    out.state=.inr (.inr (texHierarchyClockVerdictMaterial r.decision)) ∧ paid≤500011*fuel+1 ∧
    (∀ i≤fuel,mid.tape (12,mid.heads 12+Int.ofNat i)=some (decide (i<fuel))) ∧
    (texHierarchyPhysicalDiagonalActualRigRawMaterial mid).heads 12=c.heads 0 ∧
    (∀ z,(texHierarchyPhysicalDiagonalActualRigRawMaterial mid).tape (12,z)=c.tape (0,z)) ∧
    (∀ i,i≠12 → ∀ z,(texHierarchyPhysicalDiagonalActualRigRawMaterial mid).tape (i,z)=none):=by
  intro fuel clockPaid seed mid raw r paid out
  let A:=texHierarchyPhysicalDiagonalClockBankMaterial
  let B:=texHierarchyPhysicalDiagonalRigBankMaterial
  let P:=texHierarchyPhysicalDiagonalRigPutMaterial
  let G:=texHierarchyPhysicalDiagonalRigGetMaterial
  obtain ⟨done,_clockHead,marks,sourceHead,sourceEcho,park,echo,clockBill,first⟩:=
    texHierarchyPhysicalDiagonalClockMountedMaterial n positive c entry input inputEnd inputHome cold
  have early : ∀ t<clockPaid,texHierarchyPhysicalDiagonalClockGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state
    have absent : st≠.inr 2:=first t ht
    change texHierarchyPhysicalDiagonalClockGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalDiagonalClockGateMaterial,neq]
  have hit : texHierarchyPhysicalDiagonalClockGateMaterial mid.state=some (.inl texHierarchyPhysicalRigColdModeMaterial):=by
    rw [show mid.state=.inr 2 from done]; rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 26 (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool) (Option Bool):=
    ⟨.inl texHierarchyPhysicalRigColdModeMaterial,mid.heads,mid.tape⟩
  let small:=texHierarchySameAlphabetClockedPhysicalLiftMaterial raw (fun z=>mid.tape (12,z)) (mid.heads 12)
  have smallEq : texHierarchyPhysicalIndexedProjectMaterial P next=small:=texHierarchyPhysicalDiagonalRigProjectionMaterial mid
  obtain ⟨bill,actualRig⟩:=texHierarchySameAlphabetPhysicalClockMeasuredBoundMaterial texHierarchyPhysicalRigUniversalTableMaterial
    texHierarchyPhysicalRigUniversalAnswerMaterial fuel raw (fun z=>mid.tape (12,z)) (mid.heads 12) marks
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) (r.paid+1) next
  have projection:=(texHierarchyPhysicalIndexedLiftRunMaterial P G texHierarchyPhysicalDiagonalRigChartMaterial
    texHierarchyPhysicalRigClockedTableMaterial next (r.paid+1)).1
  rw [smallEq] at projection
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalDiagonalClockGateMaterial seed clockPaid
      (r.paid+1) (.inl texHierarchyPhysicalRigColdModeMaterial) early hit
  have state : final.state=.inr (texHierarchyClockVerdictMaterial r.decision):=
    (congrArg (fun x=>x.state) projection).trans (congrArg (fun x=>x.state) actualRig)
  have fuelPos : 0<fuel:=Nat.mul_pos positive (texHierarchyClockLambdaExactMaterial n).1
  refine ⟨?_,?_,marks,sourceHead,sourceEcho,?_⟩
  · rw [actual];exact congrArg Sum.inr state
  · have left : clockPaid≤500009*fuel:=clockBill
    have right : r.paid+1≤fuel+1:=bill
    dsimp only [paid]
    omega
  · intro i hi z
    have disjoint : 13≤(P i.castSucc).val:=by
      by_cases smallI : i.val<12
      · change 13≤(if h:i.castSucc.val<12 then (⟨i.castSucc.val+13,by omega⟩:Fin 26) else _).val
        have smallCast : i.castSucc.val<12:=smallI
        rw [dite_eq_left smallCast]
        change 13≤i.castSucc.val+13
        omega
      · have i13 : i=13:=by
          apply Fin.ext
          have h:=i.isLt
          have not12 : i.val≠12:=by intro eq;exact hi (Fin.ext eq)
          omega
        subst i
        decide
    have ne : P i.castSucc≠0:=by intro eq;rw [eq] at disjoint;omega
    exact (echo (P i.castSucc) disjoint z).trans (cold _ ne z)

end TwoTapes.Physical.Preparation
