module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical local two-terminal splice, not a second machine.
Before either old terminal the genuine old rows are embedded,
and the first matching terminal executes the actual new row.
This specializes the manuscript's empty/nonempty source branch. -/
def texEpochEitherTerminalSplice {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (gate1 gate2 : Fin n) (launch : Fin m) : Table (n+m) a b :=
  fun q x y=>
    if h : q.val<n then
      let q0 : Fin n:=⟨q.val,h⟩
      if q0=gate1 ∨ q0=gate2 then
        let row:=next launch x y
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
      else
        let row:=old q0 x y
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      let row:=next ⟨q.val-n,by have cap:=q.isLt; omega⟩ x y
      ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

/-- Actual two-terminal bank replay. The old concrete run reaches
one of its two real exit modes and no old exit earlier. The
existing new raw run is launched from that exact reached image. -/
theorem texEpochEitherTerminalSpliceAtFirst {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (gate1 gate2 : Fin n) (launch : Fin m)
    (c : Configuration n a b) (paid : Nat)
    (hit : (run old c paid).state=gate1 ∨ (run old c paid).state=gate2)
    (earlier : ∀ t<paid,(run old c t).state≠gate1 ∧ (run old c t).state≠gate2) :
    let T:=texEpochEitherTerminalSplice old next gate1 gate2 launch
    let R:=run T (phaseSpliceOldCfg m c)
    let tail:=run next (phaseSpliceView launch (run old c paid))
    (∀ t≤paid,R t=phaseSpliceOldCfg m (run old c t)) ∧
    (∀ i,R (paid+(i+1))=phaseSpliceNewCfg n (tail (i+1))) := by
  intro T R tail
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other1 : q≠gate1) (other2 : q≠gate2) :
      let row:=old q x y
      T (phaseSpliceOldMode m q) x y=
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have cap : (phaseSpliceOldMode m q).val<n := q.isLt
    have idx : (⟨(phaseSpliceOldMode m q).val,cap⟩ : Fin n)=q := Fin.ext rfl
    unfold T texEpochEitherTerminalSplice
    rw [dite_eq_left cap]
    dsimp only
    rw [idx,ite_eq_right (fun h=>h.elim other1 other2)]
  have launchRow (q : Fin n) (x : Fin a) (y : Fin b) (selected : q=gate1∨q=gate2) :
      let row:=next launch x y
      T (phaseSpliceOldMode m q) x y=
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have cap : (phaseSpliceOldMode m q).val<n := q.isLt
    have idx : (⟨(phaseSpliceOldMode m q).val,cap⟩ : Fin n)=q := Fin.ext rfl
    unfold T texEpochEitherTerminalSplice
    rw [dite_eq_left cap]
    dsimp only
    rw [idx,ite_eq_left selected]
  have newRow (q : Fin m) (x : Fin a) (y : Fin b) :
      let row:=next q x y
      T (phaseSpliceNewMode n q) x y=
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have no : ¬(phaseSpliceNewMode n q).val<n := by change ¬n+q.val<n; omega
    unfold T texEpochEitherTerminalSplice
    rw [dite_eq_right no]
    have idx : (⟨(phaseSpliceNewMode n q).val-n,by have cap:=q.isLt; change n+q.val-n<m; omega⟩ : Fin m)=q := by
      apply Fin.ext
      change n+q.val-n=q.val
      omega
    rw [idx]
  have oldPrefix (t : Nat) (ht : t≤paid) : R t=phaseSpliceOldCfg m (run old c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have before : t<paid := by omega
      change step T (R t)=phaseSpliceOldCfg m (step old (run old c t))
      rw [ih before.le]
      let x:=run old c t
      change step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x)
      unfold step phaseSpliceOldCfg
      dsimp only
      rw [oldRow x.state _ _ (earlier t before).1 (earlier t before).2]
  refine ⟨oldPrefix,?_⟩
  intro i
  induction i with
  | zero =>
    change step T (R paid)=phaseSpliceNewCfg n (step next (phaseSpliceView launch (run old c paid)))
    rw [oldPrefix paid (Nat.le_refl _)]
    let x:=run old c paid
    change step T (phaseSpliceOldCfg m x)=phaseSpliceNewCfg n (step next (phaseSpliceView launch x))
    unfold step phaseSpliceOldCfg phaseSpliceNewCfg phaseSpliceView
    dsimp only
    rw [launchRow x.state _ _ hit]
  | succ i ih =>
    change step T (R (paid+(i+1)))=phaseSpliceNewCfg n (step next (tail (i+1)))
    rw [ih]
    let x:=tail (i+1)
    change step T (phaseSpliceNewCfg n x)=phaseSpliceNewCfg n (step next x)
    unfold step phaseSpliceNewCfg
    dsimp only
    rw [newRow x.state _ _]

end TwoTapes.Physical.Preparation
