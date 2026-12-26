module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def phaseSpliceOldMode {n : Nat} (m : Nat) (q : Fin n) : Fin (n+m) :=
  ⟨q.val,Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right n m)⟩

def phaseSpliceNewMode (n : Nat) {m : Nat} (q : Fin m) : Fin (n+m) :=
  ⟨n+q.val,Nat.add_lt_add_left q.isLt n⟩

def phaseSpliceOldCfg (m : Nat) {n a b : Nat} (c : Configuration n a b) :
    Configuration (n+m) a b :=
  ⟨phaseSpliceOldMode m c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def phaseSpliceNewCfg (n : Nat) {m a b : Nat} (c : Configuration m a b) :
    Configuration (n+m) a b :=
  ⟨phaseSpliceNewMode n c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def phaseSpliceView {n m a b : Nat} (launch : Fin m) (c : Configuration n a b) :
    Configuration m a b :=
  ⟨launch,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- One fixed finite table on a disjoint sum of phases. The outgoing
old handoff row executes the actual new launch row immediately on
the same scanned symbols; no extra launch tick is inserted. -/
def phaseSpliceTable {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (handoff : Fin n) (launch : Fin m) : Table (n+m) a b := fun q x y =>
  if h : q.val<n then
    let phase : Fin n := ⟨q.val,h⟩
    if phase=handoff then
      let row := next launch x y
      ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      let row := old phase x y
      ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
  else
    let phase : Fin m := ⟨q.val-n,by have bound := q.isLt; omega⟩
    let row := next phase x y
    ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

/-- The old trace is exact through its first handoff, including its
old mode at the splice clock. From the next tick onward the new
trace is exact in the disjoint new mode range. -/
theorem runPhaseSpliceAtFirst {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (handoff : Fin n) (launch : Fin m) (source : Configuration n a b) (first : Nat)
    (hit : (run old source first).state=handoff)
    (earlier : ∀ t : Nat, t<first → (run old source t).state≠handoff) :
    let oldRun := run old source
    let r := run (phaseSpliceTable old next handoff launch) (phaseSpliceOldCfg m source)
    let suffix := run next (phaseSpliceView launch (oldRun first))
    (∀ t : Nat, t≤first → r t=phaseSpliceOldCfg m (oldRun t)) ∧
    (∀ i : Nat, r (first+(i+1))=phaseSpliceNewCfg n (suffix (i+1))) := by
  let T := phaseSpliceTable old next handoff launch
  let oldRun := run old source
  let r := run T (phaseSpliceOldCfg m source)
  let suffix := run next (phaseSpliceView launch (oldRun first))
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other : q≠handoff) :
      let row := old q x y
      T (phaseSpliceOldMode m q) x y =
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceTable
    rw [dite_eq_left lo]
    dsimp only
    rw [index,ite_eq_right other]
  have launchRow (q : Fin n) (x : Fin a) (y : Fin b) (hits : q=handoff) :
      let row := next launch x y
      T (phaseSpliceOldMode m q) x y =
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceTable
    rw [dite_eq_left lo]
    dsimp only
    rw [index,ite_eq_left hits]
  have newRow (q : Fin m) (x : Fin a) (y : Fin b) :
      let row := next q x y
      T (phaseSpliceNewMode n q) x y =
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have outside : ¬(phaseSpliceNewMode n q).val<n := by
      change ¬(n+q.val<n)
      omega
    have index (bound : (phaseSpliceNewMode n q).val-n<m) :
        (⟨(phaseSpliceNewMode n q).val-n,bound⟩ : Fin m)=q := by
      apply Fin.ext
      change n+q.val-n=q.val
      omega
    unfold T phaseSpliceTable
    rw [dite_eq_right outside]
    dsimp only
    rw [index]
  have oldStep (x : Configuration n a b) (other : x.state≠handoff) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x) := by
    have row := oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) other
    dsimp only at row
    unfold step phaseSpliceOldCfg
    dsimp only
    rw [row]
  have launchStep (x : Configuration n a b) (same : x.state=handoff) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceNewCfg n (step next (phaseSpliceView launch x)) := by
    have row := launchRow x.state (x.tapeA x.headA) (x.tapeB x.headB) same
    dsimp only at row
    unfold step phaseSpliceOldCfg phaseSpliceNewCfg phaseSpliceView
    dsimp only
    rw [row]
  have newStep (x : Configuration m a b) :
      step T (phaseSpliceNewCfg n x)=phaseSpliceNewCfg n (step next x) := by
    have row := newRow x.state (x.tapeA x.headA) (x.tapeB x.headB)
    dsimp only at row
    unfold step phaseSpliceNewCfg
    dsimp only
    rw [row]
  have before (t : Nat) (ht : t≤first) : r t=phaseSpliceOldCfg m (oldRun t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have pre : t<first := (Nat.lt_succ_self t).trans_le ht
      change step T (r t)=phaseSpliceOldCfg m (step old (oldRun t))
      rw [ih pre.le]
      exact oldStep (oldRun t) (earlier t pre)
  have after (i : Nat) : r (first+(i+1))=phaseSpliceNewCfg n (suffix (i+1)) := by
    induction i with
    | zero =>
      change step T (r first)=phaseSpliceNewCfg n (step next (phaseSpliceView launch (oldRun first)))
      rw [before first (Nat.le_refl _)]
      exact launchStep (oldRun first) hit
    | succ i ih =>
      change step T (r (first+(i+1)))=phaseSpliceNewCfg n (step next (suffix (i+1)))
      rw [ih]
      exact newStep (suffix (i+1))
  exact ⟨before,after⟩

end TwoTapes.Physical.WindowReturnTransfer.CounterFallback
