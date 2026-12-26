module
public import WindowTexOriginalHierarchyPhysicalAlphabetClockReadyMaterial
public import WindowTexOriginalHierarchyPhysicalConstructibleRigProjectionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalAlphabetRigGateMaterial {Q : Type} [DecidableEq Q] (stop : Q)
    (q : TexHierarchyPhysicalAlphabetPrepControlMaterial⊕Q):Option (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool):=
  match q with
  | .inl _=>none
  | .inr st=>if st=stop then some (.inl texHierarchyPhysicalRigColdModeMaterial) else none

def texHierarchyPhysicalAlphabetRigBankMaterial {p : Nat} {Γ : Type} [DecidableEq Γ] (mark : Γ) (output : Fin p):=
  texHierarchyOrdinaryFieldLiftTableMaterial
    (texHierarchyPhysicalClockRigGetMaterial mark (Fin.castAdd 14 output))
    texHierarchyPhysicalClockRigPutMaterial
    (texHierarchyPhysicalIndexedLiftTableMaterial (texHierarchyPhysicalConstructibleRigPutMaterial output)
      (texHierarchyPhysicalConstructibleRigGetMaterial output) texHierarchyPhysicalRigClockedTableMaterial)

def texHierarchyPhysicalAlphabetPhaseMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C)
    (texHierarchyPhysicalAlphabetRigBankMaterial C.mark C.output)
    (texHierarchyPhysicalAlphabetRigGateMaterial C.stop)

/-- True actual Γ-mark clock projection. The same physical
output head is used by each paid primitive row of the
interpreter; the extra fields do not require any new motion. -/
theorem texHierarchyPhysicalAlphabetRigMountedMaterial {p : Nat} {Q Γ : Type} [DecidableEq Γ]
    (mark blank : Γ) (apart : mark≠blank) (output : Fin p)
    (mid : TexHierarchyOrdinaryConfigurationMaterial (p+14) Q (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    (fuel : Nat) (fresh : ∀ i z,(mid.tape (i,z)).2.1=false)
    (marks : ∀ i≤fuel,(mid.tape (Fin.castAdd 14 output,mid.heads (Fin.castAdd 14 output)+Int.ofNat i)).1=
      if i<fuel then mark else blank):
    let get:=texHierarchyPhysicalClockRigGetMaterial mark (Fin.castAdd 14 output)
    let projected:=texHierarchyOrdinaryFieldProjectMaterial get mid
    let raw:=texHierarchyPhysicalConstructibleRigClockRawMaterial output projected
    let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) fuel raw
    let next : TexHierarchyOrdinaryConfigurationMaterial (p+14) (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool)
      (TexHierarchyPhysicalClockAlphabetMaterial Γ):=⟨.inl texHierarchyPhysicalRigColdModeMaterial,mid.heads,mid.tape⟩
    let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetRigBankMaterial mark output))
      (r.paid+1) next
    final.state=.inr (texHierarchyClockVerdictMaterial r.decision) ∧ r.paid+1≤fuel+1 ∧
    (∀ i≤fuel,projected.tape (Fin.castAdd 14 output,projected.heads (Fin.castAdd 14 output)+Int.ofNat i)=some (decide (i<fuel))):=by
  intro get projected raw r next final
  let clock:=Fin.castAdd 14 output
  let P:=texHierarchyPhysicalConstructibleRigPutMaterial output
  let G:=texHierarchyPhysicalConstructibleRigGetMaterial output
  let T:=texHierarchyPhysicalIndexedLiftTableMaterial P G texHierarchyPhysicalRigClockedTableMaterial
  have chart : ∀ i≤fuel,projected.tape (clock,projected.heads clock+Int.ofNat i)=some (decide (i<fuel)):=by
    intro i hi
    let z:=mid.heads clock+Int.ofNat i
    change texHierarchyPhysicalClockRigGetMaterial mark clock clock (mid.tape (clock,z))=_
    apply texHierarchyPhysicalClockRigFreshMarkMaterial mark blank apart clock _ (fresh clock z)
    exact (marks i hi).trans (by
      by_cases before : i<fuel <;> simp [before])
  let localSeed:=texHierarchyOrdinaryFieldProjectMaterial get next
  have smallEq : texHierarchyPhysicalIndexedProjectMaterial P localSeed=
      texHierarchySameAlphabetClockedPhysicalLiftMaterial raw (fun z=>projected.tape (clock,z)) (projected.heads clock):=
    texHierarchyPhysicalConstructibleRigProjectionMaterial output projected
  have field : texHierarchyOrdinaryFieldProjectMaterial get final=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (r.paid+1) localSeed:=
    texHierarchyOrdinaryFieldLiftRunMaterial get texHierarchyPhysicalClockRigPutMaterial
      (texHierarchyPhysicalClockRigLensMaterial mark clock) T next (r.paid+1)
  have projection:=(texHierarchyPhysicalIndexedLiftRunMaterial P G (texHierarchyPhysicalConstructibleRigChartMaterial output)
    texHierarchyPhysicalRigClockedTableMaterial localSeed (r.paid+1)).1
  rw [smallEq] at projection
  obtain ⟨bill,actual⟩:=texHierarchySameAlphabetPhysicalClockMeasuredBoundMaterial texHierarchyPhysicalRigUniversalTableMaterial
    texHierarchyPhysicalRigUniversalAnswerMaterial fuel raw (fun z=>projected.tape (clock,z)) (projected.heads clock) chart
  exact ⟨((congrArg (fun x=>x.state) field).trans (congrArg (fun x=>x.state) projection)).trans
      (congrArg (fun x=>x.state) actual),bill,chart⟩

end TwoTapes.Physical.Preparation
