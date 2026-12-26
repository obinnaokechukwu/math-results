module

public import WindowUnaryBReturnShortCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

private theorem unaryBReturnShortLeftRow {a b : Nat}
    (old : Table 29 a b) (suffix : Table 73 a b) (q : Fin 29) (x : Fin a) (y : Fin b)
    (notFinal : q≠28) :
    let row := old q x y
    unaryBReturnShortTable old suffix (unaryBReturnShortOldMode q) x y =
      ⟨unaryBReturnShortOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  have before : unaryBReturnShortOldMode q≠28 := fun eq =>
    notFinal (Fin.ext (congrArg (fun k : Fin 102 => k.val) eq))
  have valid : (unaryBReturnShortOldMode q).val<29 := q.isLt
  unfold unaryBReturnShortTable
  dsimp only
  rw [ite_eq_right before,dite_eq_left valid]; rfl

private theorem unaryBReturnShortRightRow {a b : Nat}
    (old : Table 29 a b) (suffix : Table 73 a b) (q : Fin 73) (x : Fin a) (y : Fin b) :
    let row := suffix q x y
    unaryBReturnShortTable old suffix (unaryBReturnShortNewMode q) x y =
      ⟨unaryBReturnShortNewMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  have no : unaryBReturnShortNewMode q≠28 := by
    intro bad
    have eq := congrArg (fun k : Fin 102 => k.val) bad
    change 29+q.val=28 at eq
    omega
  have switched : ¬((unaryBReturnShortNewMode q).val<29) := by
    change ¬(29+q.val<29)
    omega
  have index : (unaryBReturnShortNewMode q).val-29=q.val := by
    change 29+q.val-29=q.val
    omega
  have mode : Fin.ofNat 73 q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
  unfold unaryBReturnShortTable
  dsimp only
  rw [ite_eq_right no,dite_eq_right switched,index,mode]

theorem unaryBReturnShortOriginal {a b : Nat}
    (old : Table 29 a b) (suffix : Table 73 a b) (c : Configuration 29 a b) (first : Nat)
    (earlier : ∀ t : Nat, t<first → (run old c t).state≠28) :
    ∀ t : Nat, t≤first → run (unaryBReturnShortTable old suffix) (unaryBReturnShortOldCfg c) t=
      unaryBReturnShortOldCfg (run old c t) := by
  have one (x : Configuration 29 a b) (safe : x.state≠28) :
      step (unaryBReturnShortTable old suffix) (unaryBReturnShortOldCfg x)=unaryBReturnShortOldCfg (step old x) := by
    unfold step unaryBReturnShortOldCfg
    dsimp only
    rw [unaryBReturnShortLeftRow old suffix x.state (x.tapeA x.headA) (x.tapeB x.headB) safe]
  intro t ht
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (unaryBReturnShortTable old suffix) (run (unaryBReturnShortTable old suffix) (unaryBReturnShortOldCfg c) j)=
      unaryBReturnShortOldCfg (step old (run old c j))
    rw [ih (by omega)]
    exact one _ (earlier j (by omega))

theorem unaryBReturnShortDelegate {a b : Nat}
    (old : Table 29 a b) (suffix : Table 73 a b) (c : Configuration 73 a b) (t : Nat) :
    run (unaryBReturnShortTable old suffix) (unaryBReturnShortNewCfg c) t=
      unaryBReturnShortNewCfg (run suffix c t) := by
  have one (x : Configuration 73 a b) :
      step (unaryBReturnShortTable old suffix) (unaryBReturnShortNewCfg x)=unaryBReturnShortNewCfg (step suffix x) := by
    unfold step unaryBReturnShortNewCfg
    dsimp only
    rw [unaryBReturnShortRightRow old suffix x.state (x.tapeA x.headA) (x.tapeB x.headB)]
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (unaryBReturnShortTable old suffix) (run (unaryBReturnShortTable old suffix) (unaryBReturnShortNewCfg c) j)=
      unaryBReturnShortNewCfg (step suffix (run suffix c j))
    rw [ih]
    exact one _

private theorem unaryBReturnShortKeep {n : Nat} (w : Int → Fin n) (p : Int) :
    overwrite w p (w p)=w := by
  funext z
  by_cases same : z=p
  · subst z; simp [overwrite]
  · simp [overwrite,same]

theorem unaryBReturnShortPaidEntry {a b : Nat}
    (old : Table 29 a b) (suffix : Table 73 a b) (c : Configuration 29 a b) (ready : c.state=28) :
    step (unaryBReturnShortTable old suffix) (unaryBReturnShortOldCfg c)=
      unaryBReturnShortNewCfg ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  have mode : (unaryBReturnShortOldCfg c).state=28 := by
    change unaryBReturnShortOldMode c.state=28
    rw [ready]
    rfl
  unfold step
  dsimp only
  rw [mode]
  have row : unaryBReturnShortTable old suffix 28 ((unaryBReturnShortOldCfg c).tapeA (unaryBReturnShortOldCfg c).headA)
      ((unaryBReturnShortOldCfg c).tapeB (unaryBReturnShortOldCfg c).headB)=
      ⟨unaryBReturnShortNewMode 0,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ := rfl
  rw [row]
  change (⟨unaryBReturnShortNewMode 0,overwrite c.tapeA c.headA (c.tapeA c.headA),
    overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+0⟩ : Configuration 102 a b)=_
  rw [unaryBReturnShortKeep,unaryBReturnShortKeep,Int.add_zero,Int.add_zero]; rfl

end TwoTapes.Physical.Preparation
