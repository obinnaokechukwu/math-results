module
public import WindowTexFixedBFrameSlotsActualOriginalScaleAllocatorBound
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texSelectedAllocatorEchoWord {a : Nat} (t : Int→Fin a) (z : Int) :
    overwrite t z (t z)=t := by
  funext x
  by_cases h : x=z
  · subst x
    simp [overwrite]
  · simp [overwrite,h]

private theorem texSelectedAllocatorRunAppend {q a b : Nat} (T : Table q a b)
    (c : Configuration q a b) (i j : Nat) :
    run T c (i+j)=run T (run T c i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step T (run T c (i+j))=step T (run T (run T c i) j)
    rw [ih]

/-- The actual terminal row is an echo with both heads staying. -/
theorem texActualSelectedAllocatorTerminalEcho {a b raw : Nat}
    (K : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a→Bool→Bool→Fin a)
    (lo hi : Fin b→Bool) (c : Configuration (texFrameSlotsModeCount K) a b)
    (stop : c.state=texFrameSlotsPaidStop K) :
    step (texFrameSlotsCyclicTable K F putFirst putLater lo hi) c=c := by
  have val : c.state.val=texFrameSlotsAux K+2 := congrArg Fin.val stop
  have h1 : ¬c.state.val<12 := by unfold texFrameSlotsAux at val; omega
  have h2 : ¬c.state.val<16 := by unfold texFrameSlotsAux at val; omega
  have h3 : ¬c.state.val<texFrameSlotsAux K := by omega
  have h4 : c.state.val≠texFrameSlotsAux K := by omega
  have h5 : c.state.val≠texFrameSlotsAux K+1 := by omega
  have row : texFrameSlotsCyclicTable K F putFirst putLater lo hi c.state
      (c.tapeA c.headA) (c.tapeB c.headB)=⟨c.state,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ := by
    simp only [texFrameSlotsCyclicTable,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5]
  cases c with
  | mk state tapeA tapeB headA headB =>
    unfold step
    dsimp only at row ⊢
    rw [row]
    change (⟨state,overwrite tapeA headA (tapeA headA),overwrite tapeB headB (tapeB headB),headA+0,headB+0⟩ :
      Configuration (texFrameSlotsModeCount K) a b)=_
    rw [texSelectedAllocatorEchoWord,texSelectedAllocatorEchoWord,Int.add_zero,Int.add_zero]

private theorem texSelectedAllocatorFirstHit (P : Nat→Prop) (n : Nat) (hit : ∃ j≤n, P j) :
    ∃ j≤n, P j ∧ ∀ i<j, ¬P i := by
  classical
  induction n with
  | zero =>
    obtain ⟨j,hj,hp⟩ := hit
    have eq : j=0 := by omega
    subst j
    refine ⟨0,Nat.le_refl _,hp,?_⟩
    intro i hi
    omega
  | succ n ih =>
    by_cases earlier : ∃ j≤n, P j
    · obtain ⟨j,hj,hp,none⟩ := ih earlier
      exact ⟨j,by omega,hp,none⟩
    · obtain ⟨j,hj,hp⟩ := hit
      have eq : j=n+1 := by
        by_contra ne
        exact earlier ⟨j,by omega,hp⟩
      subst j
      refine ⟨n+1,Nat.le_refl _,hp,?_⟩
      intro i hi hiP
      exact earlier ⟨i,by omega,hiP⟩

/-- The first actual paid terminal time is bounded by the measured
nominal cycle invoice. Since the terminal row echoes, its configuration
is exactly the measured endpoint. No terminal echo is charged as work. -/
theorem texActualSelectedAllocatorFirstStop {a b raw : Nat}
    (K : Nat) (F : TexSlotCounterLens b raw)
    (putFirst putLater : Fin a→Bool→Bool→Fin a)
    (lo hi : Fin b→Bool) (c : Configuration (texFrameSlotsModeCount K) a b)
    (paid : Nat) :
    let T:=texFrameSlotsCyclicTable K F putFirst putLater lo hi
    (run T c paid).state=texFrameSlotsPaidStop K →
    ∃ first≤paid, (run T c first).state=texFrameSlotsPaidStop K ∧
      (∀ i<first,(run T c i).state≠texFrameSlotsPaidStop K) ∧
      run T c first=run T c paid := by
  intro T hit
  obtain ⟨first,le,atStop,earlier⟩ := texSelectedAllocatorFirstHit
    (fun t=>(run T c t).state=texFrameSlotsPaidStop K) paid ⟨paid,Nat.le_refl _,hit⟩
  have stay : ∀ j, run T (run T c first) j=run T c first := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (run T (run T c first) j)=run T c first
      rw [ih]
      exact texActualSelectedAllocatorTerminalEcho K F putFirst putLater lo hi (run T c first) atStop
  refine ⟨first,le,atStop,earlier,?_⟩
  have split : first+(paid-first)=paid := by omega
  calc
    run T c first=run T (run T c first) (paid-first) := (stay _).symm
    _=run T c (first+(paid-first)) := (texSelectedAllocatorRunAppend T c first _).symm
    _=run T c paid := congrArg (run T c) split

end TwoTapes.Physical.Preparation
