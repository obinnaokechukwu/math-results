module

public import WindowUnaryBReturnCore

public section

namespace TwoTapes.Physical.Preparation

/-- Replay the exact full original trace through the genuine first
q27, including all B stripe writes. No branch executes earlier. -/
theorem unaryBReturnOriginal {a b : Nat} (old : Table 28 a b) (isLow : Fin b → Bool)
    (c : Configuration 28 a b) (first : Nat)
    (earlier : ∀ t : Nat, t<first → (run old c t).state≠27) :
    ∀ t : Nat, t≤first →
      run (unaryBReturnTable old isLow) (unaryBReturnOldCfg c) t=
        unaryBReturnOldCfg (run old c t) := by
  have one (x : Configuration 28 a b) (safe : x.state≠27) :
      step (unaryBReturnTable old isLow) (unaryBReturnOldCfg x)=unaryBReturnOldCfg (step old x) := by
    have row (q : Fin 28) (u : Fin a) (v : Fin b) (safe : q≠27) :
        let oldRow := old q u v
        unaryBReturnTable old isLow (unaryBReturnOldMode q) u v =
          ⟨unaryBReturnOldMode oldRow.state,oldRow.writeA,oldRow.writeB,oldRow.moveA,oldRow.moveB⟩ := by
      have no : unaryBReturnOldMode q≠27 :=
        fun e => safe (Fin.ext (congrArg (fun k : Fin 29 => k.val) e))
      have active : (unaryBReturnOldMode q).val<28 := q.isLt
      unfold unaryBReturnTable
      dsimp only
      rw [ite_eq_right no,dite_eq_left active]; rfl
    unfold step unaryBReturnOldCfg
    dsimp only
    rw [row x.state (x.tapeA x.headA) (x.tapeB x.headB) safe]
  intro t ht
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (unaryBReturnTable old isLow)
      (run (unaryBReturnTable old isLow) (unaryBReturnOldCfg c) j)=
      unaryBReturnOldCfg (step old (run old c j))
    rw [ih (by omega)]
    exact one _ (earlier j (by omega))

end TwoTapes.Physical.Preparation
