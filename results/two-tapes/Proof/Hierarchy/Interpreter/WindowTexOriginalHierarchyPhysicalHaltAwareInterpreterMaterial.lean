module
public import WindowTexOriginalHierarchyPhysicalInterpreterHaltCheckMaterial
public import WindowTexOriginalHierarchyPhysicalInterpreterRepeatedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalHaltAwareControlMaterial:=Fin 5⊕TexHierarchyPhysicalInstructionCycleControlMaterial

def texHierarchyPhysicalHaltAwareGateMaterial (q : Fin 5) : Option TexHierarchyPhysicalInstructionCycleControlMaterial :=
  if q=4 then some texHierarchyPhysicalInstructionStartMaterial else none

def texHierarchyPhysicalHaltAwareRoundTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalInterpreterHaltCheckTableMaterial
    texHierarchyPhysicalInstructionCycleTableMaterial texHierarchyPhysicalHaltAwareGateMaterial

/-- The fixed interpreter performs an actual unary canonical
state check before every transition. Halt results are finite
ordinary control states (not a supplied semantic answer).
The completed physical instruction returns to that check by
one real stationary row. -/
def texHierarchyPhysicalHaltAwareTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool) :=
  fun st xs=>match st with
  | .inr (.inr j)=>if j=2 then ⟨.inl 0,xs,fun _=>.stay⟩ else texHierarchyPhysicalHaltAwareRoundTableMaterial st xs
  | _=>texHierarchyPhysicalHaltAwareRoundTableMaterial st xs

def texHierarchyPhysicalHaltAwareAnswerMaterial (st : TexHierarchyPhysicalHaltAwareControlMaterial) : Option Bool :=
  match st with
  | .inl q=>if q=2 then some false else if q=3 then some true else none
  | _=>none

theorem texHierarchyPhysicalHaltAwareLiveMaterial (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool))
    (live : c.state≠.inr (.inr 2)) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial c=
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial c:=by
  have row : texHierarchyPhysicalHaltAwareTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      texHierarchyPhysicalHaltAwareRoundTableMaterial c.state (texHierarchyOrdinaryScanMaterial c):=by
    cases eq : c.state with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr q=>
        have neq : q≠2:=by intro same;exact live (by rw [eq,same])
        simp [texHierarchyPhysicalHaltAwareTableMaterial,neq]
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]

theorem texHierarchyPhysicalHaltAwareResetMaterial (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool))
    (done : c.state=.inr (.inr 2)) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial c=
      ⟨.inl 0,c.heads,c.tape⟩:=by
  have row : texHierarchyPhysicalHaltAwareTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨.inl 0,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by rw [done];rfl
  have actual:=texHierarchyOrdinaryEchoMoveStepMaterial texHierarchyPhysicalHaltAwareTableMaterial c (.inl 0) _ row
  rw [actual]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyPhysicalHaltAwarePrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool)) (t : Nat)
    (first : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial) j c).state≠.inr (.inr 2)) :
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) t c=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial) t c:=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalHaltAwareRoundTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    have live : c.state≠.inr (.inr 2):=first 0 (Nat.zero_lt_succ _)
    have rest : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j next).state≠.inr (.inr 2):=
      fun j hj=>first (j+1) (Nat.succ_lt_succ hj)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial c)=_
    rw [texHierarchyPhysicalHaltAwareLiveMaterial c live]
    exact ih next rest

/-- Actual live canonical interpreter cycle. The physical state
check consumes two real strokes, then the actual body and
description restore, then the single real reset. The next
configuration represents the actual original transition.
No finite physical answer appears at any strict prior tick. -/
theorem texHierarchyPhysicalHaltAwareStepMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (base : Fin 2→Int)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) (live : 2≤x.state.val)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool))
    (mode : c.state=.inl 0) (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c) :
    let cyclePaid:=texHierarchyPhysicalInstructionCyclePaidMaterial original x
    let paid:=2+1+cyclePaid+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) paid c
    out.state=.inl 0 ∧ TexHierarchyPhysicalInterpreterFrameMaterial original base (texHierarchyOrdinaryStepMaterial original x) out ∧
    (∀ t<paid,texHierarchyPhysicalHaltAwareAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) t c).state=none) :=by
  intro cyclePaid paid out
  let T:=texHierarchyPhysicalInterpreterHaltCheckTableMaterial
  let U:=texHierarchyPhysicalInstructionCycleTableMaterial
  let raw : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,c.heads,c.tape⟩
  have seedEq : texHierarchyOrdinaryRetagMaterial Sum.inl raw=c:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact mode.symm
    · rfl
    · rfl
  have rawState : TexHierarchyPhysicalUnaryOperandMaterial raw 1 (raw.heads 1) x.state.val:=frame.state
  have not0 : x.state.val≠0:=by omega
  have not1 : x.state.val≠1:=by omega
  have checkPaid : texHierarchyPhysicalInterpreterHaltCheckPaidMaterial x.state.val=2:=by simp [texHierarchyPhysicalInterpreterHaltCheckPaidMaterial,not0]
  have checkResult : texHierarchyPhysicalInterpreterHaltCheckResultMaterial x.state.val=4:=by simp [texHierarchyPhysicalInterpreterHaltCheckResultMaterial,not0,not1]
  obtain ⟨done,heads,echo,first⟩:=texHierarchyPhysicalInterpreterHaltCheckMaterial x.state.val raw rfl rawState
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 2 raw
  have done4 : mid.state=4:=by rw [checkPaid,checkResult] at done;exact done
  have midHeads : mid.heads=c.heads:=by rw [checkPaid] at heads;exact heads
  have midEcho : mid.tape=c.tape:=by rw [checkPaid] at echo;exact echo
  have checkFirst : ∀ j<2,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j raw).state=0∨
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j raw).state=1:=by rw [checkPaid] at first;exact first
  have early : ∀ j<2,texHierarchyPhysicalHaltAwareGateMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j raw).state=none:=by
    intro j hj
    rcases checkFirst j hj with h|h <;> rw [h] <;> rfl
  have hit : texHierarchyPhysicalHaltAwareGateMaterial mid.state=some texHierarchyPhysicalInstructionStartMaterial:=by rw [done4];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have sameHeads : next.heads=c.heads:=midHeads
  have sameTape : next.tape=c.tape:=midEcho
  have nextEq : next=⟨0,c.heads,c.tape⟩:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · exact sameHeads
    · exact sameTape
  have nextFrame : TexHierarchyPhysicalInterpreterFrameMaterial original base x next:=by rw [nextEq];exact texHierarchyPhysicalInterpreterFrameRetagMaterial original base x c 0 frame
  let cycleSeed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next)))
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) cyclePaid cycleSeed
  obtain ⟨endMode,endFrame,_endHome,endFirst⟩:=texHierarchyPhysicalInterpreterCycleMeasuredMaterial original base x next rfl nextFrame
  have round : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial) (2+1+cyclePaid) c=
      texHierarchyOrdinaryRetagMaterial Sum.inr final:=by
    rw [←seedEq]
    exact texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalHaltAwareGateMaterial raw 2 cyclePaid
      texHierarchyPhysicalInstructionStartMaterial early hit
  have noReset : ∀ j<2+1+cyclePaid,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial) j c).state≠.inr (.inr 2):=by
    intro j hj impossible
    rw [←seedEq] at impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalHaltAwareGateMaterial raw 2 cyclePaid
      texHierarchyPhysicalInstructionStartMaterial early hit (fun st=>st=.inr 2) (fun i hi=>endFirst i hi) j hj)
      ⟨.inr 2,impossible,rfl⟩
  have actual : out=⟨.inl 0,final.heads,final.tape⟩:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) (2+1+cyclePaid+1) c=_
    rw [texHierarchyPrimitiveRunAppendMaterial,texHierarchyPhysicalHaltAwarePrefixMaterial c (2+1+cyclePaid) noReset,round]
    exact texHierarchyPhysicalHaltAwareResetMaterial _ (congrArg Sum.inr endMode)
  refine ⟨?_,?_,?_⟩
  · rw [actual]
  · rw [actual]
    exact texHierarchyPhysicalInterpreterFrameRetagMaterial original base _ final (Sum.inl (0:Fin 5) : TexHierarchyPhysicalHaltAwareControlMaterial) endFrame
  · intro t ht
    have bound : t≤2+1+cyclePaid:=by omega
    have same:=texHierarchyPhysicalHaltAwarePrefixMaterial c t (fun j hj=>noReset j (Nat.lt_of_lt_of_le hj bound))
    rw [same,←seedEq]
    by_cases before : t≤2
    · have left:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalHaltAwareGateMaterial raw t (fun j hj=>early j (Nat.lt_of_lt_of_le hj before))
      change texHierarchyPhysicalHaltAwareAnswerMaterial (texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalHaltAwareGateMaterial)) t
          (texHierarchyOrdinaryRetagMaterial Sum.inl raw)).state=none
      rw [left]
      by_cases strict : t<2
      · rcases checkFirst t strict with eq|eq
        · change texHierarchyPhysicalHaltAwareAnswerMaterial (.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t raw).state)=none
          rw [eq];rfl
        · change texHierarchyPhysicalHaltAwareAnswerMaterial (.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t raw).state)=none
          rw [eq];rfl
      · have date : t=2:=by omega
        subst t
        change texHierarchyPhysicalHaltAwareAnswerMaterial (.inl mid.state)=none
        rw [done4];rfl
    · let j:=t-(2+1)
      have date : t=2+1+j:=by dsimp [j];omega
      have right:=texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalHaltAwareGateMaterial raw 2 j
        texHierarchyPhysicalInstructionStartMaterial early hit
      change texHierarchyPhysicalHaltAwareAnswerMaterial (texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalHaltAwareGateMaterial)) t
          (texHierarchyOrdinaryRetagMaterial Sum.inl raw)).state=none
      rw [date,right]
      rfl

end TwoTapes.Physical.Preparation
