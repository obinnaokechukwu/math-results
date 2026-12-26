module
public import WindowTexOriginalRepeatableInterposeBeforeFirstGateMaterial
public import WindowTexOriginalRepeatablePostWidthRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualWidthRunAddMaterial {n a b : Nat} (T : Table n a b)
    (c : Configuration n a b) (s t : Nat) :
    run T c (s+t)=run T (run T c s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T c (s+t))=step T (run T (run T c s) t)
    rw [ih]

/-- A real paid positive width bank, its original resume row, and
then the original upper run through the actual same postbank words
and heads. The first outgoing gate tick is paid exactly once. -/
theorem texActualRepeatableMeasuredWidthThenOldUpperMaterial
    {q p a b : Nat} (old : Table q a b) (bank : Table p a b)
    (gate : Fin q) (launch done : Fin p) (lower : Nat)
    (gateBelow : gate.val<lower)
    (closed : ∀ mode x y,lower≤(mode : Fin q).val → lower≤(old mode x y).state.val)
    (here : Configuration (q+1+p) a b)
    (arrived : here.state=phaseSpliceOldMode p gate.castSucc)
    (paid : Nat) (pos : 0<paid)
    (hits : (run bank (phaseSpliceView launch here) paid).state=done)
    (before : ∀ t<paid,(run bank (phaseSpliceView launch here) t).state≠done) :
    let endBank := run bank (phaseSpliceView launch here) paid
    let seed := phaseSpliceView gate endBank
    let z := step old seed
    lower≤z.state.val →
    let T := texOriginalRepeatableWidthInterpose old bank gate launch done
    let R := run T here
    R paid=⟨phaseSpliceOldMode p (Fin.last q),endBank.tapeA,endBank.tapeB,endBank.headA,endBank.headB⟩ ∧
    (∀ t,0<t → t<paid → R t=phaseSpliceNewCfg (q+1) (run bank (phaseSpliceView launch here) t)) ∧
    (∀ t,R (paid+1+t)=texWidthRepeatableOldView (p:=p) (run old seed (1+t))) := by
  intro endBank seed z entered T R
  obtain ⟨resume,paidRow,inside⟩ :=
    texOriginalRepeatableWidthInterposeAtReachedGate old bank gate launch done here arrived paid pos hits before
  have atNext : R (paid+1)=texWidthRepeatableOldView (p:=p) z := paidRow
  refine ⟨resume,inside,?_⟩
  intro t
  calc
    R (paid+1+t)=run T (R (paid+1)) t := texActualWidthRunAddMaterial T here (paid+1) t
    _=run T (texWidthRepeatableOldView (p:=p) z) t := by rw [atNext]
    _=texWidthRepeatableOldView (p:=p) (run old z t) :=
      texOriginalRepeatablePostWidthRun old bank gate launch done lower gateBelow closed z entered t
    _=texWidthRepeatableOldView (p:=p) (run old seed (1+t)) := by
      exact congrArg (texWidthRepeatableOldView (p:=p)) (texActualWidthRunAddMaterial old seed 1 t).symm

/-- True zero branch: the first row is a different physically reached
old state, and the immediately entered upper region excludes the
width trigger for every subsequent tick. No positive bank is paid. -/
theorem texActualRepeatableSkipWidthThenOldUpperMaterial
    {q p a b : Nat} (old : Table q a b) (bank : Table p a b)
    (gate : Fin q) (launch done : Fin p) (lower : Nat)
    (gateBelow : gate.val<lower)
    (closed : ∀ mode x y,lower≤(mode : Fin q).val → lower≤(old mode x y).state.val)
    (seed : Configuration q a b) (skip : seed.state≠gate)
    (entered : lower≤(step old seed).state.val) :
    ∀ t,run (texOriginalRepeatableWidthInterpose old bank gate launch done)
      (texWidthRepeatableOldView (p:=p) seed) t=
      texWidthRepeatableOldView (p:=p) (run old seed t) := by
  have region (i : Nat) : lower≤(run old seed (1+i)).state.val := by
    induction i with
    | zero => exact entered
    | succ i ih =>
      let z := run old seed (1+i)
      exact closed z.state (z.tapeA z.headA) (z.tapeB z.headB) ih
  intro t
  apply texOriginalRepeatableInterposeBeforeFirstGate old bank gate launch done seed t _ t (Nat.le_refl _)
  intro j _ bad
  by_cases zero : j=0
  · subst j
    exact skip bad
  · have e : 1+(j-1)=j := by omega
    have h := region (j-1)
    rw [e,bad] at h
    omega

end TwoTapes.Physical.Preparation
