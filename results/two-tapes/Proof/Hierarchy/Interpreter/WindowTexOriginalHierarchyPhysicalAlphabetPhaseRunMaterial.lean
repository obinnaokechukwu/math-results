module
public import WindowTexOriginalHierarchyPhysicalAlphabetRigMountedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Complete actual nonempty input phase on the shared
arbitrary finite Γ×overlay alphabet. The cost includes
the actual binary→unary preparation, clock generation,
parser, initialization, and every primitive interpreter
row. Original input and unopened rig fields are projected
from the same single reached physical clock cut. -/
theorem texHierarchyPhysicalAlphabetPhaseRunMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (n : Nat) (positive : 0<n) (atLeast : n≤g n)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+14) (Fin 4) (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    (entry : c.state=0)
    (input : ∀ i<n,(c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat i)).2.2≠none)
    (delimiter : (c.tape (texHierarchyPhysicalAlphabetInputSourceMaterial p,
      c.heads (texHierarchyPhysicalAlphabetInputSourceMaterial p)+Int.ofNat n)).2.2=none)
    (cold : ∀ i,i≠texHierarchyPhysicalAlphabetInputSourceMaterial p → ∀ z,(c.tape (i,z)).2.2=none)
    (fresh : ∀ i z,(c.tape (i,z)).2.1=false)
    (blankChart : ∀ i:Fin (p+14),i.val<p → ∀ z,(c.tape (i,z)).1=C.blank):
    let source:=texHierarchyPhysicalAlphabetInputSourceMaterial p
    let clock:=Fin.castAdd 14 C.output
    let seed:=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c:
      TexHierarchyOrdinaryConfigurationMaterial (p+14) TexHierarchyPhysicalAlphabetPrepControlMaterial
        (TexHierarchyPhysicalClockAlphabetMaterial Γ))
    ∃ cut≤4*n+8+C.constant*g n,
      let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalAlphabetReadyBankMaterial g gp C)) cut seed
      let projected:=texHierarchyOrdinaryFieldProjectMaterial (texHierarchyPhysicalClockRigGetMaterial C.mark clock) mid
      let raw:=texHierarchyPhysicalConstructibleRigClockRawMaterial C.output projected
      let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
        (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) (g n) raw
      let paid:=cut+1+(r.paid+1)
      let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial
        (texHierarchyPhysicalAlphabetPhaseMaterial g gp C)) paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
      out.state=.inr (.inr (texHierarchyClockVerdictMaterial r.decision)) ∧ paid≤(C.constant+15)*g n ∧
      (∀ i≤g n,projected.tape (clock,projected.heads clock+Int.ofNat i)=some (decide (i<g n))) ∧
      (texHierarchyPhysicalConstructibleRigRawMaterial C.output projected).heads 12=c.heads source ∧
      (∀ z,(texHierarchyPhysicalConstructibleRigRawMaterial C.output projected).tape (12,z)=(c.tape (source,z)).2.2) ∧
      (∀ i,i≠12 → ∀ z,(texHierarchyPhysicalConstructibleRigRawMaterial C.output projected).tape (i,z)=none):=by
  intro source clock seed
  let A:=texHierarchyPhysicalAlphabetReadyBankMaterial g gp C
  let B:=texHierarchyPhysicalAlphabetRigBankMaterial C.mark C.output
  let P:=texHierarchyPhysicalConstructibleRigPutMaterial C.output
  obtain ⟨cut,clockBill,done,marks,midFresh,sourceHead,sourceEcho,_park,echo,first⟩:=
    texHierarchyPhysicalAlphabetReadyMountedMaterial g gp C n positive c entry input delimiter cold fresh blankChart
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) cut seed
  have early : ∀ t<cut,texHierarchyPhysicalAlphabetRigGateMaterial C.stop
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) t seed).state
    have absent : st≠.inr C.stop:=first t ht
    change texHierarchyPhysicalAlphabetRigGateMaterial C.stop st=none
    cases eq:st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠C.stop:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalAlphabetRigGateMaterial,neq]
  have hit : texHierarchyPhysicalAlphabetRigGateMaterial C.stop mid.state=some (.inl texHierarchyPhysicalRigColdModeMaterial):=by
    rw [show mid.state=.inr C.stop from done]
    simp [texHierarchyPhysicalAlphabetRigGateMaterial]
  let projected:=texHierarchyOrdinaryFieldProjectMaterial (texHierarchyPhysicalClockRigGetMaterial C.mark clock) mid
  let raw:=texHierarchyPhysicalConstructibleRigClockRawMaterial C.output projected
  let r:=texHierarchyPrimitiveClockMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
    (fun x=>texHierarchyPhysicalRigUniversalAnswerMaterial x.state) (g n) raw
  let paid:=cut+1+(r.paid+1)
  let next : TexHierarchyOrdinaryConfigurationMaterial (p+14) (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool)
    (TexHierarchyPhysicalClockAlphabetMaterial Γ):=⟨.inl texHierarchyPhysicalRigColdModeMaterial,mid.heads,mid.tape⟩
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) (r.paid+1) next
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetPhaseMaterial g gp C))
    paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
  obtain ⟨term,bill,chart⟩:=texHierarchyPhysicalAlphabetRigMountedMaterial C.mark C.blank C.apart C.output mid (g n) midFresh marks
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B (texHierarchyPhysicalAlphabetRigGateMaterial C.stop)
      seed cut (r.paid+1) (.inl texHierarchyPhysicalRigColdModeMaterial) early hit
  have sourceEq : P (12:Fin 14).castSucc=source:=texHierarchyPhysicalConstructibleRigSourceMaterial C.output
  have clockBelow : clock.val<p:=C.output.isLt
  have sourceDiff : source≠clock:=by
    intro eq
    have v:=congrArg Fin.val eq
    change p=clock.val at v
    omega
  refine ⟨cut,clockBill,?_,?_,chart,?_,?_,?_⟩
  · change out.state=.inr (.inr (texHierarchyClockVerdictMaterial r.decision))
    rw [actual];exact congrArg Sum.inr term
  · have right : r.paid+1≤g n+1:=bill
    have gpos : 1≤g n:=by omega
    change paid≤(C.constant+15)*g n
    dsimp only [paid]
    rw [Nat.add_mul]
    omega
  · change mid.heads (P (12:Fin 14).castSucc)=c.heads source
    rw [sourceEq]
    exact sourceHead
  · intro z
    change texHierarchyPhysicalClockRigGetMaterial C.mark clock (P (12:Fin 14).castSucc)
      (mid.tape (P (12:Fin 14).castSucc,z))=(c.tape (source,z)).2.2
    rw [sourceEq,texHierarchyPhysicalClockRigOtherMaterial C.mark clock source sourceDiff]
    exact sourceEcho z
  · intro i hi z
    have work : p<(P i.castSucc).val:=texHierarchyPhysicalConstructibleRigWorkMaterial C.output i hi
    have ne : P i.castSucc≠source:=by
      intro eq
      have v:=congrArg Fin.val eq
      change (P i.castSucc).val=p at v
      omega
    have clockNe : P i.castSucc≠clock:=by
      intro eq
      have v:=congrArg Fin.val eq
      change (P i.castSucc).val=clock.val at v
      omega
    change texHierarchyPhysicalClockRigGetMaterial C.mark clock (P i.castSucc) (mid.tape (P i.castSucc,z))=none
    rw [texHierarchyPhysicalClockRigOtherMaterial C.mark clock (P i.castSucc) clockNe]
    exact (echo (P i.castSucc) work z).trans (cold _ ne z)

end TwoTapes.Physical.Preparation
