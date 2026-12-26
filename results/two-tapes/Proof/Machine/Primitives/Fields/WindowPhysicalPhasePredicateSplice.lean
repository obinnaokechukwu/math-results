module
public import WindowPhysicalConservativePhaseSplice

@[expose] public section

namespace TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fixed finite table on a disjoint sum of phases. The outgoing
old handoff row executes the actual new launch row immediately on
the same scanned symbols; no extra launch tick is inserted. -/
def phaseSpliceWhenTable {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (fires : Fin n → Prop) [DecidablePred fires] (launch : Fin m) : Table (n+m) a b := fun q x y =>
  if h : q.val<n then
    let phase : Fin n := ⟨q.val,h⟩
    if fires phase then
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
theorem runPhaseSpliceWhenAtFirst {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (fires : Fin n → Prop) [DecidablePred fires] (launch : Fin m) (source : Configuration n a b) (first : Nat)
    (hit : fires (run old source first).state)
    (earlier : ∀ t : Nat, t<first → ¬fires (run old source t).state) :
    let oldRun := run old source
    let r := run (phaseSpliceWhenTable old next fires launch) (phaseSpliceOldCfg m source)
    let suffix := run next (phaseSpliceView launch (oldRun first))
    (∀ t : Nat, t≤first → r t=phaseSpliceOldCfg m (oldRun t)) ∧
    (∀ i : Nat, r (first+(i+1))=phaseSpliceNewCfg n (suffix (i+1))) := by
  let T := phaseSpliceWhenTable old next fires launch
  let oldRun := run old source
  let r := run T (phaseSpliceOldCfg m source)
  let suffix := run next (phaseSpliceView launch (oldRun first))
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other : ¬fires q) :
      let row := old q x y
      T (phaseSpliceOldMode m q) x y =
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceWhenTable
    rw [dite_eq_left lo]
    dsimp only
    rw [index,ite_eq_right other]
  have launchRow (q : Fin n) (x : Fin a) (y : Fin b) (hits : fires q) :
      let row := next launch x y
      T (phaseSpliceOldMode m q) x y =
        ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceWhenTable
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
    unfold T phaseSpliceWhenTable
    rw [dite_eq_right outside]
    dsimp only
    rw [index]
  have oldStep (x : Configuration n a b) (other : ¬fires x.state) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x) := by
    have row := oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) other
    dsimp only at row
    unfold step phaseSpliceOldCfg
    dsimp only
    rw [row]
  have launchStep (x : Configuration n a b) (same : fires x.state) :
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

/-- For a fixed decisive prefix, selecting by a fixed finite gate
predicate gives the same entire run as selecting its actual winning
gate. The former table does not depend on which gate wins. -/
theorem runPhaseSpliceWhenAgreesAtFirst {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (fires : Fin n → Prop) [DecidablePred fires]
    (handoff : Fin n) (launch : Fin m) (source : Configuration n a b) (first : Nat)
    (hit : (run old source first).state=handoff) (accepted : fires handoff)
    (earlier : ∀ t : Nat, t<first → ¬fires (run old source t).state) :
    ∀ t,
      run (phaseSpliceWhenTable old next fires launch) (phaseSpliceOldCfg m source) t=
      run (phaseSpliceTable old next handoff launch) (phaseSpliceOldCfg m source) t := by
  have hit' : fires (run old source first).state := hit.symm ▸ accepted
  have only (t : Nat) (small : t<first) : (run old source t).state≠handoff := by
    intro h
    exact earlier t small (h.symm ▸ accepted)
  have left := runPhaseSpliceWhenAtFirst old next fires launch source first hit' earlier
  have right := runPhaseSpliceAtFirst old next handoff launch source first hit only
  intro t
  by_cases small : t≤first
  · exact (left.1 t small).trans (right.1 t small).symm
  · have time : t=first+((t-first-1)+1) := by omega
    rw [time]
    exact (left.2 _).trans (right.2 _).symm

/-- Installing a common subsequent phase respects exact equality
of the two clocks, including the configuration at the first switch. -/
theorem runPhaseSpliceOfRunEq {n m a b : Nat}
    (old₁ old₂ : Table n a b) (next : Table m a b)
    (handoff : Fin n) (launch : Fin m) (source : Configuration n a b) (first : Nat)
    (hit : (run old₂ source first).state=handoff)
    (earlier : ∀ t : Nat, t<first → (run old₂ source t).state≠handoff)
    (same : ∀ t, run old₁ source t=run old₂ source t) :
    ∀ t,
      run (phaseSpliceTable old₁ next handoff launch) (phaseSpliceOldCfg m source) t=
      run (phaseSpliceTable old₂ next handoff launch) (phaseSpliceOldCfg m source) t := by
  have hit₁ : (run old₁ source first).state=handoff := by rw [same]; exact hit
  have early₁ (t : Nat) (small : t<first) : (run old₁ source t).state≠handoff := by
    rw [same]
    exact earlier t small
  have left := runPhaseSpliceAtFirst old₁ next handoff launch source first hit₁ early₁
  have right := runPhaseSpliceAtFirst old₂ next handoff launch source first hit earlier
  intro t
  by_cases small : t≤first
  · exact (left.1 t small).trans ((congrArg (phaseSpliceOldCfg m) (same t)).trans (right.1 t small).symm)
  · have time : t=first+((t-first-1)+1) := by omega
    rw [time]
    have tailEq := congrArg (fun c => phaseSpliceNewCfg n
      (run next (phaseSpliceView launch c) ((t-first-1)+1))) (same first)
    exact (left.2 _).trans (tailEq.trans (right.2 _).symm)

end TwoTapes.Physical.WindowReturnTransfer.CounterFallback
