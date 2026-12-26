module
public import WindowTexOriginalHierarchyPhysicalCanonicalMachineMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryClockCopyRowsMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHeaderMeasuredMaterial
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyCanonicalInitialStepMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) (entry : x.state=M.start) :
    let encoded:=texHierarchyCanonicalConfigurationMaterial M x
    let start : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin (q+3)) (Fin (a+3)):=⟨2,encoded.heads,encoded.tape⟩
    texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M) start=encoded:=by
  intro encoded start
  have row : texHierarchyCanonicalMachineTableMaterial M start.state (texHierarchyOrdinaryScanMaterial start)=
      ⟨texHierarchyCanonicalStateMaterial M.start,texHierarchyOrdinaryScanMaterial start,fun _=>.stay⟩:=by
    have state : start.state=2:=rfl
    have n0 : (2:Fin (q+3))≠0:=by
      intro eq;have v:=congrArg Fin.val eq;change 2=0 at v;omega
    have n1 : (2:Fin (q+3))≠1:=by
      intro eq;have v:=congrArg Fin.val eq;change 2=1 at v;omega
    simp [texHierarchyCanonicalMachineTableMaterial,state,n0,n1]
  have paid:=texHierarchyOrdinaryEchoMoveStepMaterial (texHierarchyCanonicalMachineTableMaterial M) start
    (texHierarchyCanonicalStateMaterial M.start) _ row
  rw [paid]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · exact congrArg texHierarchyCanonicalStateMaterial entry.symm
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyCanonicalHaltStepMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a)) (b : Bool) (answer : M.answer x.state=some b):
    let encoded:=texHierarchyCanonicalConfigurationMaterial M x
    texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M) encoded=
      ⟨if b then 1 else 0,encoded.heads,encoded.tape⟩:=by
  intro encoded
  have n0 : texHierarchyCanonicalStateMaterial x.state≠0:=by intro eq;have h:=congrArg Fin.val eq;change x.state.val+3=0 at h;omega
  have n1 : texHierarchyCanonicalStateMaterial x.state≠1:=by intro eq;have h:=congrArg Fin.val eq;change x.state.val+3=1 at h;omega
  have n2 : texHierarchyCanonicalStateMaterial x.state≠2:=by intro eq;have h:=congrArg Fin.val eq;change x.state.val+3=2 at h;omega
  have row : texHierarchyCanonicalMachineTableMaterial M encoded.state (texHierarchyOrdinaryScanMaterial encoded)=
      ⟨if b then 1 else 0,texHierarchyOrdinaryScanMaterial encoded,fun _=>.stay⟩:=by
    change texHierarchyCanonicalMachineTableMaterial M (texHierarchyCanonicalStateMaterial x.state) _=_
    unfold texHierarchyCanonicalMachineTableMaterial
    rw [dite_eq_right (fun h=>h.elim n0 n1),dite_eq_right n2]
    have old : (⟨(texHierarchyCanonicalStateMaterial x.state).val-3,by have h:=x.state.isLt;change x.state.val+3-3<q;omega⟩:Fin q)=x.state:=by
      apply Fin.ext;change x.state.val+3-3=x.state.val;omega
    dsimp only
    rw [old,answer]
  have paid:=texHierarchyOrdinaryEchoMoveStepMaterial (texHierarchyCanonicalMachineTableMaterial M) encoded
    (if b then 1 else 0) _ row
  rw [paid]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i;exact Int.add_zero _
  · rfl

theorem texHierarchyCanonicalRunMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (t : Nat) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (before : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i x).state=none) :
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M)) t
      (texHierarchyCanonicalConfigurationMaterial M x)=
    texHierarchyCanonicalConfigurationMaterial M (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t x):=by
  induction t generalizing x with
  | zero=>rfl
  | succ t ih=>
    let next:=texHierarchyOrdinaryStepMaterial M.table x
    have running : M.answer x.state=none:=before 0 (Nat.zero_lt_succ _)
    have future : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i next).state=none:=
      fun i hi=>before (i+1) (Nat.succ_lt_succ hi)
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M)) t
      (texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M) (texHierarchyCanonicalConfigurationMaterial M x))=_
    rw [texHierarchyCanonicalRunningStepMaterial M x running]
    exact ih next future

/-- The normalized finite machine reaches the true designated
answer 0/1 after exactly the original running steps plus two
real stationary wrapper instructions. This ensures the fixed
physical interpreter need only inspect the first two actual
unary state cells to decide the canonical terminal. -/
theorem texHierarchyCanonicalActualAnswerMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (t : Nat) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (entry : x.state=M.start) (before : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i x).state=none)
    (b : Bool) (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t x).state=some b) :
    let encoded:=texHierarchyCanonicalConfigurationMaterial M x
    let start : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin (q+3)) (Fin (a+3)):=⟨2,encoded.heads,encoded.tape⟩
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyCanonicalMachineTableMaterial M)) (t+2) start
    out.state=if b then 1 else 0:=by
  intro encoded start out
  let T:=texHierarchyCanonicalMachineTableMaterial M
  let y:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t x
  have launch : texHierarchyOrdinaryStepMaterial T start=encoded:=texHierarchyCanonicalInitialStepMaterial M x entry
  have run : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t encoded=texHierarchyCanonicalConfigurationMaterial M y:=
    texHierarchyCanonicalRunMaterial M t x before
  have edge : texHierarchyOrdinaryStepMaterial T (texHierarchyCanonicalConfigurationMaterial M y)=
      ⟨if b then 1 else 0,y.heads,fun z=>texHierarchyCanonicalSymbolMaterial M (y.tape z)⟩:=
    texHierarchyCanonicalHaltStepMaterial M y b answer
  have actual : out=texHierarchyOrdinaryStepMaterial T (texHierarchyCanonicalConfigurationMaterial M y):=by
    have clock : t+2=1+(t+1):=by omega
    unfold out
    rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (t+1) (texHierarchyOrdinaryStepMaterial T start)=_
    rw [launch,texHierarchyPrimitiveRunLastStepMaterial,run]
  rw [actual,edge]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Actual first canonical answer; all earlier states are
live, including the real normalized start and old terminal
state just before its final wrapper step. -/
theorem texHierarchyCanonicalStrictAnswerMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (t : Nat) (x : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin q) (Fin a))
    (entry : x.state=M.start) (before : ∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i x).state=none)
    (b : Bool) (answer : M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t x).state=some b) :
    let encoded:=texHierarchyCanonicalConfigurationMaterial M x
    let start : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin (q+3)) (Fin (a+3)):=⟨2,encoded.heads,encoded.tape⟩
    let T:=texHierarchyCanonicalMachineTableMaterial M
    (∀ i<t+2,2≤(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i start).state.val) ∧
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (t+2) start).state=(if b then 1 else 0):=by
  intro encoded start T
  refine ⟨?_,texHierarchyCanonicalActualAnswerMaterial M t x entry before b answer⟩
  intro i hi
  cases i with
  | zero=>
    change 2≤2
    omega
  | succ i=>
    have le : i≤t:=by omega
    have launch : texHierarchyOrdinaryStepMaterial T start=encoded:=texHierarchyCanonicalInitialStepMaterial M x entry
    have earlier : ∀ j<i,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) j x).state=none:=
      fun j hj=>before j (Nat.lt_of_lt_of_le hj le)
    change 2≤(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) i
      (texHierarchyOrdinaryStepMaterial T start)).state.val
    rw [launch,texHierarchyCanonicalRunMaterial M i x earlier]
    change 2≤(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i x).state.val+3
    omega

end TwoTapes.Physical.Preparation
