module
public import WindowTexOriginalHierarchyPhysicalHaltAwareInterpreterMaterial
public import WindowTexOriginalHierarchyPhysicalInterpreterCostMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalHaltAwareTerminalMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (base : Fin 2→Int)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (halt : x.state.val<2)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool))
    (mode : c.state=.inl 0) (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c) :
    let paid:=texHierarchyPhysicalInterpreterHaltCheckPaidMaterial x.state.val
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) paid c
    texHierarchyPhysicalHaltAwareAnswerMaterial out.state=some (decide (x.state.val=1)) ∧
    (∀ j<paid,texHierarchyPhysicalHaltAwareAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) j c).state=none) :=by
  intro paid out
  let T:=texHierarchyPhysicalInterpreterHaltCheckTableMaterial
  let U:=texHierarchyPhysicalInstructionCycleTableMaterial
  let raw : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,c.heads,c.tape⟩
  have seedEq : texHierarchyOrdinaryRetagMaterial Sum.inl raw=c:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact mode.symm
    · rfl
    · rfl
  have rawState : TexHierarchyPhysicalUnaryOperandMaterial raw 1 (raw.heads 1) x.state.val:=frame.state
  obtain ⟨done,_heads,_echo,first⟩:=texHierarchyPhysicalInterpreterHaltCheckMaterial x.state.val raw rfl rawState
  have early : ∀ j<paid,texHierarchyPhysicalHaltAwareGateMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j raw).state=none:=by
    intro j hj
    rcases first j hj with eq|eq <;> rw [eq] <;> rfl
  have noReset : ∀ j<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial) j c).state≠.inr (.inr 2):=by
    intro j hj impossible
    rw [←seedEq] at impossible
    have left:=texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalHaltAwareGateMaterial raw j
      (fun i hi=>early i (Nat.lt_trans hi hj))
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryPhaseTableMaterial T U texHierarchyPhysicalHaltAwareGateMaterial))
      j (texHierarchyOrdinaryRetagMaterial Sum.inl raw)).state=.inr (.inr 2) at impossible
    rw [left] at impossible
    exact Sum.inl_ne_inr impossible
  have same : ∀ j≤paid,texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) j c=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j raw):=by
    intro j hj
    calc
      _=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareRoundTableMaterial) j c:=
        texHierarchyPhysicalHaltAwarePrefixMaterial c j (fun i hi=>noReset i (Nat.lt_of_lt_of_le hi hj))
      _=_:=by
        rw [←seedEq]
        exact texHierarchyOrdinaryPhaseLeftRunMaterial T U texHierarchyPhysicalHaltAwareGateMaterial raw j
          (fun i hi=>early i (Nat.lt_of_lt_of_le hi hj))
  refine ⟨?_,?_⟩
  · have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid raw):=same paid (Nat.le_refl _)
    rw [actual]
    change texHierarchyPhysicalHaltAwareAnswerMaterial (.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid raw).state)=_
    rw [done]
    have which : x.state.val=0∨x.state.val=1:=by omega
    rcases which with eq|eq <;> simp [eq,texHierarchyPhysicalInterpreterHaltCheckResultMaterial,texHierarchyPhysicalHaltAwareAnswerMaterial]
  · intro j hj
    rw [same j (Nat.le_of_lt hj)]
    change texHierarchyPhysicalHaltAwareAnswerMaterial (.inl (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j raw).state)=none
    rcases first j hj with eq|eq <;> rw [eq] <;> rfl

def texHierarchyPhysicalHaltAwareRunPaidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) :
    Nat→TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)→Nat
  | 0,x=>texHierarchyPhysicalInterpreterHaltCheckPaidMaterial x.state.val
  | t+1,x=>2+1+texHierarchyPhysicalInstructionCyclePaidMaterial T x+1+
    texHierarchyPhysicalHaltAwareRunPaidMaterial T t (texHierarchyOrdinaryStepMaterial T x)

/-- Full actual measured physical simulation to the first
canonical finite answer. The original machine's true ordinary
least halt time, not an assumed interpreted run, determines
the proof clock. Every earlier actual physical interpreter
tick has no answer. The final answer is read from actual unary
state bytes by the ordinary fixed halt-check controller. -/
theorem texHierarchyPhysicalHaltAwareRunMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (base : Fin 2→Int)
    (t : Nat) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalHaltAwareControlMaterial (Option Bool))
    (mode : c.state=.inl 0) (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c)
    (live : ∀ j<t,2≤(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial original) j x).state.val)
    (halt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial original) t x).state.val<2):
    let paid:=texHierarchyPhysicalHaltAwareRunPaidMaterial original t x
    let y:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial original) t x
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) paid c
    texHierarchyPhysicalHaltAwareAnswerMaterial out.state=some (decide (y.state.val=1)) ∧
    (∀ j<paid,texHierarchyPhysicalHaltAwareAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalHaltAwareTableMaterial) j c).state=none) :=by
  induction t generalizing x c with
  | zero=>
    intro paid y out
    exact texHierarchyPhysicalHaltAwareTerminalMaterial original base x halt c mode frame
  | succ t ih=>
    intro paid y out
    let T:=texHierarchyPhysicalHaltAwareTableMaterial
    let y1:=texHierarchyOrdinaryStepMaterial original x
    let firstPaid:=2+1+texHierarchyPhysicalInstructionCyclePaidMaterial original x+1
    let c1:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) firstPaid c
    have active : 2≤x.state.val:=live 0 (Nat.zero_lt_succ _)
    obtain ⟨mode1,frame1,first⟩:=texHierarchyPhysicalHaltAwareStepMaterial original base x active c mode frame
    have laterLive : ∀ j<t,2≤(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial original) j y1).state.val:=
      fun j hj=>live (j+1) (Nat.succ_lt_succ hj)
    have laterHalt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial original) t y1).state.val<2:=halt
    obtain ⟨answer,later⟩:=ih y1 c1 mode1 frame1 laterLive laterHalt
    have actual : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (texHierarchyPhysicalHaltAwareRunPaidMaterial original t y1) c1:=by
      unfold out
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T)
        (firstPaid+texHierarchyPhysicalHaltAwareRunPaidMaterial original t y1) c=_
      rw [texHierarchyPrimitiveRunAppendMaterial]
    refine ⟨?_,?_⟩
    · rw [actual];exact answer
    · intro j hj
      by_cases before : j<firstPaid
      · exact first j before
      · let k:=j-firstPaid
        have date : j=firstPaid+k:=by dsimp [k];omega
        have short : k<texHierarchyPhysicalHaltAwareRunPaidMaterial original t y1:=by
          have total : paid=firstPaid+texHierarchyPhysicalHaltAwareRunPaidMaterial original t y1:=rfl
          rw [total] at hj
          dsimp [k]
          omega
        have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c=
            texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) k c1:=by
          rw [date,texHierarchyPrimitiveRunAppendMaterial]
        rw [same]
        exact later k short

theorem texHierarchyPhysicalHaltAwareRunCostMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) (t : Nat)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)):
    texHierarchyPhysicalHaltAwareRunPaidMaterial original t x≤
      (texHierarchyPhysicalInterpreterCostCapMaterial original+3)*t+2 :=by
  induction t generalizing x with
  | zero=>
    change texHierarchyPhysicalInterpreterHaltCheckPaidMaterial x.state.val≤_
    unfold texHierarchyPhysicalInterpreterHaltCheckPaidMaterial
    split <;> omega
  | succ t ih=>
    rw [texHierarchyPhysicalHaltAwareRunPaidMaterial,Nat.mul_succ]
    have first:=texHierarchyPhysicalInterpreterCycleCostCapMaterial original x
    have rest:=ih (texHierarchyOrdinaryStepMaterial original x)
    omega

end TwoTapes.Physical.Preparation
