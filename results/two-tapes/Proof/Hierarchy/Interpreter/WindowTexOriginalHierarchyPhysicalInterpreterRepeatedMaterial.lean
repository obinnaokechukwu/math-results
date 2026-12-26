module
public import WindowTexOriginalHierarchyPhysicalInterpreterCycleMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

theorem texHierarchyPhysicalInterpreterLiveMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool))
    (live : c.state≠.inr 2) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial c=
      texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial c:=by
  have row : texHierarchyPhysicalInterpreterTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      texHierarchyPhysicalInstructionCycleTableMaterial c.state (texHierarchyOrdinaryScanMaterial c):=by
    cases eq : c.state with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact live (by rw [eq,same])
      simp [texHierarchyPhysicalInterpreterTableMaterial,neq]
  unfold texHierarchyOrdinaryStepMaterial
  rw [row]

theorem texHierarchyPhysicalInterpreterResetMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool))
    (done : c.state=.inr 2) :
    texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial c=
      ⟨texHierarchyPhysicalInstructionStartMaterial,c.heads,c.tape⟩:=by
  have row : texHierarchyPhysicalInterpreterTableMaterial c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨texHierarchyPhysicalInstructionStartMaterial,texHierarchyOrdinaryScanMaterial c,fun _=>.stay⟩:=by
    rw [done]
    rfl
  have actual:=texHierarchyOrdinaryEchoMoveStepMaterial texHierarchyPhysicalInterpreterTableMaterial c
    texHierarchyPhysicalInstructionStartMaterial _ row
  rw [actual]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyPhysicalInterpreterCyclePrefixMaterial
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool))
    (t : Nat) (first : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) j c).state≠.inr 2) :
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial) t c=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) t c:=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    let T:=texHierarchyPhysicalInstructionCycleTableMaterial
    let next:=texHierarchyOrdinaryStepMaterial T c
    have live : c.state≠.inr 2:=first 0 (Nat.zero_lt_succ _)
    have future : ∀ j<t,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j next).state≠.inr 2:=
      fun j hj=>first (j+1) (Nat.succ_lt_succ hj)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial) t
      (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial c)=_
    rw [texHierarchyPhysicalInterpreterLiveMaterial c live]
    exact ih next future

theorem texHierarchyPhysicalInterpreterFrameRetagMaterial {q a : Nat} {Q R : Type}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 Q (Option Bool)) (r : R)
    (frame : TexHierarchyPhysicalInterpreterFrameMaterial T base x c) :
    TexHierarchyPhysicalInterpreterFrameMaterial T base x (⟨r,c.heads,c.tape⟩:TexHierarchyOrdinaryConfigurationMaterial 12 R (Option Bool)) :=
  ⟨frame.description,frame.descriptionHome,frame.state,frame.width,frame.scratchHome,frame.leftHead,frame.rightHead,frame.leftTape,frame.rightTape⟩

/-- One actual fixed-interpreter cycle, including the genuine
physical restart row, takes any actually encoded original
configuration to the encoded true ordinary next configuration.
There is no external future input or supplied run. -/
theorem texHierarchyPhysicalInterpreterStepMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool))
    (entry : c.state=texHierarchyPhysicalInstructionStartMaterial)
    (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c) :
    let paid:=texHierarchyPhysicalInstructionCyclePaidMaterial original x+1
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial) paid c
    out.state=texHierarchyPhysicalInstructionStartMaterial ∧
    TexHierarchyPhysicalInterpreterFrameMaterial original base (texHierarchyOrdinaryStepMaterial original x) out:=by
  intro paid out
  let raw : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,c.heads,c.tape⟩
  let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl
      (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl raw)))
  have seedEq : seed=c:=by
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · exact entry.symm
    · rfl
    · rfl
  have rawFrame : TexHierarchyPhysicalInterpreterFrameMaterial original base x raw:=texHierarchyPhysicalInterpreterFrameRetagMaterial original base x c 0 frame
  obtain ⟨done,reached,_home,first⟩:=texHierarchyPhysicalInterpreterCycleMeasuredMaterial original base x raw rfl rawFrame
  let cyclePaid:=texHierarchyPhysicalInstructionCyclePaidMaterial original x
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) cyclePaid c
  have early : ∀ j<cyclePaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) j c).state≠.inr 2:=by
    intro j hj
    rw [←seedEq]
    exact first j hj
  have hit : mid.state=.inr 2:=by
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInstructionCycleTableMaterial) cyclePaid c).state=.inr 2
    rw [←seedEq]
    exact done
  have midFrame : TexHierarchyPhysicalInterpreterFrameMaterial original base (texHierarchyOrdinaryStepMaterial original x) mid:=by
    unfold mid
    rw [←seedEq]
    exact reached
  have actual : out=⟨texHierarchyPhysicalInstructionStartMaterial,mid.heads,mid.tape⟩:=by
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial) (cyclePaid+1) c=_
    rw [texHierarchyPrimitiveRunAppendMaterial,texHierarchyPhysicalInterpreterCyclePrefixMaterial c cyclePaid early]
    exact texHierarchyPhysicalInterpreterResetMaterial mid hit
  rw [actual]
  exact ⟨rfl,texHierarchyPhysicalInterpreterFrameRetagMaterial original base _ mid texHierarchyPhysicalInstructionStartMaterial midFrame⟩

/-- Actual cumulative physical clock, calculated only from the
original ordinary deterministic run. It is the proof's measured
clock, not a parameter passed to the physical interpreter table. -/
def texHierarchyPhysicalInterpreterRunPaidMaterial {q a : Nat}
    (T : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a)) :
    Nat→TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)→Nat
  | 0,_=>0
  | t+1,x=>texHierarchyPhysicalInstructionCyclePaidMaterial T x+1+
    texHierarchyPhysicalInterpreterRunPaidMaterial T t (texHierarchyOrdinaryStepMaterial T x)

/-- Arbitrarily many actual physical interpreted transitions
on the same fixed ordinary machine. The exact attained state
is again the true encoded original deterministic configuration,
with every independent frame clause maintained; it does not
assume existence of a future simulation witness. -/
theorem texHierarchyPhysicalInterpreterRunMaterial {q a : Nat}
    (original : TexHierarchyOrdinaryTableMaterial 2 (Fin q) (Fin a))
    (base : Fin 2→Int) (t : Nat) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalInstructionCycleControlMaterial (Option Bool))
    (entry : c.state=texHierarchyPhysicalInstructionStartMaterial)
    (frame : TexHierarchyPhysicalInterpreterFrameMaterial original base x c) :
    let paid:=texHierarchyPhysicalInterpreterRunPaidMaterial original t x
    let y:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial original) t x
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial) paid c
    out.state=texHierarchyPhysicalInstructionStartMaterial ∧ TexHierarchyPhysicalInterpreterFrameMaterial original base y out:=by
  induction t generalizing x c with
  | zero=>
    intro paid y out
    exact ⟨entry,frame⟩
  | succ t ih=>
    intro paid y out
    let y1:=texHierarchyOrdinaryStepMaterial original x
    let firstPaid:=texHierarchyPhysicalInstructionCyclePaidMaterial original x+1
    let c1:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial) firstPaid c
    obtain ⟨mode1,frame1⟩:=texHierarchyPhysicalInterpreterStepMaterial original base x c entry frame
    have actual : out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial)
        (texHierarchyPhysicalInterpreterRunPaidMaterial original t y1) c1:=by
      unfold out
      change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInterpreterTableMaterial)
        (firstPaid+texHierarchyPhysicalInterpreterRunPaidMaterial original t y1) c=_
      rw [texHierarchyPrimitiveRunAppendMaterial]
    rw [actual]
    exact ih y1 c1 mode1 frame1

end TwoTapes.Physical.Preparation
