module
public import WindowTexOriginalHierarchyPhysicalRigActualInitializationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual unclocked universal rig run, from its truly attained
initialization cut through the same fixed ordinary interpreter.
The caller supplies the true original ordinary first halt and
the actual initialized cut (derived independently by the fixed
initializer), not any future physical interpreter trace. -/
theorem texHierarchyPhysicalRigUniversalRunMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (qp : 2<q) (ap : 2<a) (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigInitializeControlMaterial (Option Bool))
    (cut : Nat) (base : Fin 2→Int)
    (first : ∀ t<cut,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial) t c).state≠.inr 4)
    (done : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial) cut c).state=.inr 4)
    (frame : let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigInitializeTableMaterial) cut c
      ; TexHierarchyPhysicalInterpreterFrameMaterial T base (texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits)
        (texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=2) mid))
    (t : Nat)
    (live : ∀ i<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i
      (texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits)).state.val≥2)
    (halt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
      (texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits)).state.val<2):
    let x:=texHierarchyPhysicalCanonicalColdConfigurationMaterial q a qp ap bits
    let y:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t x
    let runPaid:=texHierarchyPhysicalHaltAwareRunPaidMaterial T t x
    let paid:=cut+1+runPaid
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    texHierarchyPhysicalRigUniversalAnswerMaterial out.state=some (decide (y.state.val=1)) ∧
    (∀ i<paid,texHierarchyPhysicalRigUniversalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) i
        (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state=none) ∧
    paid≤cut+1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*t+2):=by
  intro x y runPaid paid out
  let A:=texHierarchyPhysicalRigInitializeTableMaterial
  let B:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=2) texHierarchyPhysicalHaltAwareTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) cut c
  have early : ∀ i<cut,texHierarchyPhysicalRigInitializeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) i c).state=none:=by
    intro i hi
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial A) i c).state
    have absent : st≠.inr 4:=first i hi
    change texHierarchyPhysicalRigInitializeGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠4:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalRigInitializeGateMaterial,neq]
  have hit : texHierarchyPhysicalRigInitializeGateMaterial mid.state=some (.inl 0):=by
    rw [show mid.state=.inr 4 from done]; rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool):=⟨.inl 0,mid.heads,mid.tape⟩
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=12) (r:=2) next
  have nextFrame : TexHierarchyPhysicalInterpreterFrameMaterial T base x small:=
    ⟨frame.description,frame.descriptionHome,frame.state,frame.width,frame.scratchHome,frame.leftHead,frame.rightHead,frame.leftTape,frame.rightTape⟩
  obtain ⟨answer,runFirst⟩:=texHierarchyPhysicalHaltAwareRunMaterial T base t x small rfl nextFrame live halt
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) runPaid next
  have proj:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=2) texHierarchyPhysicalHaltAwareTableMaterial next runPaid).1
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalRigInitializeGateMaterial c cut runPaid (.inl 0) early hit
  refine ⟨?_,?_,?_⟩
  · rw [actual]
    change texHierarchyPhysicalHaltAwareAnswerMaterial final.state=_
    exact (congrArg texHierarchyPhysicalHaltAwareAnswerMaterial (congrArg (fun x=>x.state) proj)).trans answer
  · intro i hi
    by_cases before : i≤cut
    · have left:=texHierarchyOrdinaryPhaseLeftRunMaterial A B texHierarchyPhysicalRigInitializeGateMaterial c i
        (fun j hj=>early j (Nat.lt_of_lt_of_le hj before))
      change texHierarchyPhysicalRigUniversalAnswerMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial A B texHierarchyPhysicalRigInitializeGateMaterial)) i
          (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state=none
      rw [left]; rfl
    · let j:=i-(cut+1)
      have date : i=cut+1+j:=by dsimp [j];omega
      have short : j<runPaid:=by dsimp [paid] at hi;dsimp [j];omega
      have reached : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalRigUniversalTableMaterial) i
          (texHierarchyOrdinaryRetagMaterial Sum.inl c)=
          texHierarchyOrdinaryRetagMaterial Sum.inr (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) j next):=by
        rw [date]
        exact texHierarchyOrdinaryPhaseMeasuredMaterial A B texHierarchyPhysicalRigInitializeGateMaterial c cut j (.inl 0) early hit
      rw [reached]
      change texHierarchyPhysicalHaltAwareAnswerMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial B) j next).state=none
      have old:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=2) texHierarchyPhysicalHaltAwareTableMaterial next j).1
      exact (congrArg texHierarchyPhysicalHaltAwareAnswerMaterial (congrArg (fun x=>x.state) old)).trans (runFirst j short)
  · have bound:=texHierarchyPhysicalHaltAwareRunCostMaterial T t x
    dsimp only [paid];omega

end TwoTapes.Physical.Preparation
