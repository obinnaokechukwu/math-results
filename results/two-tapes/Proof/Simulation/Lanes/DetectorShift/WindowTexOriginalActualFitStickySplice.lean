module
public import WindowTexOriginalActualFitStickyControlCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A literal finite phase splice with two physically reached
terminal controls and their own next launch. This carries the
sticky fit bit without a stack or tape write. The producing
terminal's next paid row executes the selected next launch on
the current scanned symbols, with no extra launch tick. -/
def texOriginalActualFitStickySplice {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (fail pass : Fin n)
    (failLaunch passLaunch : Fin m) : Table (n+m) a b := fun q x y=>
  if h:q.val<n then
    let i : Fin n:=⟨q.val,h⟩
    if i=fail then
      let row:=next failLaunch x y
      ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else if i=pass then
      let row:=next passLaunch x y
      ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      let row:=old i x y
      ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
  else
    let i : Fin m:=⟨q.val-n,by have h:=q.isLt; omega⟩
    let row:=next i x y
    ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

theorem texOriginalActualFitStickySpliceAtFirst {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (fail pass : Fin n)
    (failLaunch passLaunch : Fin m) (c : Configuration n a b) (clock : Nat)
    (hit : (run old c clock).state=fail∨(run old c clock).state=pass)
    (earlier : ∀ t<clock,(run old c t).state≠fail∧(run old c t).state≠pass) :
    let T:=texOriginalActualFitStickySplice old next fail pass failLaunch passLaunch
    let R:=run T (phaseSpliceOldCfg m c)
    let launch:=if (run old c clock).state=fail then failLaunch else passLaunch
    (∀ t≤clock,R t=phaseSpliceOldCfg m (run old c t)) ∧
    (∀ i,R (clock+(i+1))=phaseSpliceNewCfg n (run next (phaseSpliceView launch (run old c clock)) (i+1))) := by
  intro T R launch
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other : q≠fail∧q≠pass) :
      let row:=old q x y
      T (phaseSpliceOldMode m q) x y=⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro row
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T texOriginalActualFitStickySplice
    rw [dite_eq_left lo]
    dsimp only
    rw [index,ite_eq_right other.1,ite_eq_right other.2]
  have launchRow (q : Fin n) (x : Fin a) (y : Fin b) (atGate : q=fail∨q=pass) :
      let launch:=if q=fail then failLaunch else passLaunch
      let row:=next launch x y
      T (phaseSpliceOldMode m q) x y=⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro chosen row
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T texOriginalActualFitStickySplice
    rw [dite_eq_left lo]
    dsimp only
    rw [index]
    by_cases yes:q=fail
    · rw [ite_eq_left yes]
      dsimp only [row,chosen]
      rw [ite_eq_left yes]
    · have p:q=pass := atGate.resolve_left yes
      rw [ite_eq_right yes,ite_eq_left p]
      dsimp only [row,chosen]
      rw [ite_eq_right yes]
  have newRow (q : Fin m) (x : Fin a) (y : Fin b) :
      let row:=next q x y
      T (phaseSpliceNewMode n q) x y=⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro row
    have outside : ¬(phaseSpliceNewMode n q).val<n := by change ¬(n+q.val<n); omega
    have idx (h : (phaseSpliceNewMode n q).val-n<m) : (⟨(phaseSpliceNewMode n q).val-n,h⟩ : Fin m)=q := by
      apply Fin.ext; change n+q.val-n=q.val; omega
    unfold T texOriginalActualFitStickySplice
    rw [dite_eq_right outside]; dsimp only; rw [idx]
  have oldStep (x : Configuration n a b) (other : x.state≠fail∧x.state≠pass) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x) := by
    have row:=oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) other
    dsimp only at row
    unfold step phaseSpliceOldCfg
    dsimp only
    rw [row]
  have payStep (x : Configuration n a b) (atGate : x.state=fail∨x.state=pass) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceNewCfg n (step next (phaseSpliceView (if x.state=fail then failLaunch else passLaunch) x)) := by
    have row:=launchRow x.state (x.tapeA x.headA) (x.tapeB x.headB) atGate
    dsimp only at row
    unfold step phaseSpliceOldCfg phaseSpliceNewCfg phaseSpliceView
    dsimp only
    rw [row]
  have nextStep (x : Configuration m a b) : step T (phaseSpliceNewCfg n x)=phaseSpliceNewCfg n (step next x) := by
    have row:=newRow x.state (x.tapeA x.headA) (x.tapeB x.headB)
    dsimp only at row
    unfold step phaseSpliceNewCfg
    dsimp only
    rw [row]
  have before (t : Nat) (ht : t≤clock) : R t=phaseSpliceOldCfg m (run old c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt:t<clock := by omega
      change step T (R t)=phaseSpliceOldCfg m (step old (run old c t))
      rw [ih lt.le]
      exact oldStep _ (earlier t lt)
  have after (i : Nat) : R (clock+(i+1))=phaseSpliceNewCfg n (run next (phaseSpliceView launch (run old c clock)) (i+1)) := by
    induction i with
    | zero =>
      change step T (R clock)=phaseSpliceNewCfg n (step next (phaseSpliceView launch (run old c clock)))
      rw [before clock le_rfl]
      exact payStep _ hit
    | succ i ih =>
      change step T (R (clock+(i+1)))=phaseSpliceNewCfg n (step next (run next (phaseSpliceView launch (run old c clock)) (i+1)))
      rw [ih]
      exact nextStep _
  exact ⟨before,after⟩

end TwoTapes.Physical.Preparation
