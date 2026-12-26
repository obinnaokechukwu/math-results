module

public import WindowUnaryBFieldPaintCore

public section

namespace TwoTapes.Physical.Preparation

/-- Unchanged original run through the first actual q25. -/
theorem unaryBFieldPrior {a b p : Nat}
    (old26 : Table 26 a b) (C : UnaryFramePaintCodec b a p)
    (c : Configuration 26 a b) (first : Nat)
    (earlier : ∀ t : Nat, t<first → (run old26 c t).state≠25) :
    ∀ t : Nat, t≤first →
      run (unaryBFieldPaintTable old26 C) (unaryBFieldOldCfg c) t=
        unaryBFieldOldCfg (run old26 c t) := by
  have oldStep (x : Configuration 26 a b) (safe : x.state≠25) :
      step (unaryBFieldPaintTable old26 C) (unaryBFieldOldCfg x)=
        unaryBFieldOldCfg (step old26 x) := by
    have row (q : Fin 26) (u : Fin a) (v : Fin b) (safe : q≠25) :
        let old := old26 q u v
        unaryBFieldPaintTable old26 C (unaryBFieldOldMode q) u v =
          ⟨unaryBFieldOldMode old.state,old.writeA,old.writeB,old.moveA,old.moveB⟩ := by
      have no25 : unaryBFieldOldMode q≠25 :=
        fun e => safe (Fin.ext (congrArg (fun k : Fin 28 => k.val) e))
      have no26 : unaryBFieldOldMode q≠26 := by
        intro e
        have bad := congrArg (fun k : Fin 28 => k.val) e
        change q.val=26 at bad
        have good := q.isLt
        omega
      have noBranch : ¬(unaryBFieldOldMode q=25 ∨ unaryBFieldOldMode q=26) :=
        fun e => e.elim no25 no26
      have inOld : (unaryBFieldOldMode q).val<26 := q.isLt
      unfold unaryBFieldPaintTable
      dsimp only
      rw [ite_eq_right noBranch,dite_eq_left inOld]; rfl
    unfold step unaryBFieldOldCfg
    dsimp only
    rw [row x.state (x.tapeA x.headA) (x.tapeB x.headB) safe]
  intro t ht
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (unaryBFieldPaintTable old26 C) (run (unaryBFieldPaintTable old26 C) (unaryBFieldOldCfg c) j)=
      unaryBFieldOldCfg (step old26 (run old26 c j))
    rw [ih (by omega)]
    exact oldStep _ (earlier j (by omega))

/-- Literal step-by-step reuse of the proved local painter with
swapped physical axes, as long as the actual donor has not exited. -/
theorem unaryBFieldDonorReplay {a b p : Nat}
    (old26 : Table 26 a b) (C : UnaryFramePaintCodec b a p)
    (c : Configuration 26 b a) (ticks : Nat)
    (active : ∀ t : Nat, t<ticks →
      (run (unaryFramePaintTable unaryBFieldDormant C) c t).state=21 ∨
      (run (unaryFramePaintTable unaryBFieldDormant C) c t).state=24) :
    ∀ t : Nat, t≤ticks →
      run (unaryBFieldPaintTable old26 C) (unaryBFieldSwapLift c) t=
        unaryBFieldSwapLift (run (unaryFramePaintTable unaryBFieldDormant C) c t) := by
  have one (x : Configuration 26 b a) (safe : x.state=21 ∨ x.state=24) :
      step (unaryBFieldPaintTable old26 C) (unaryBFieldSwapLift x)=
        unaryBFieldSwapLift (step (unaryFramePaintTable unaryBFieldDormant C) x) := by
    have row (q : Fin 26) (u : Fin b) (v : Fin a) (safe : q=21 ∨ q=24) :
        let result := unaryFramePaintTable unaryBFieldDormant C q u v
        unaryBFieldPaintTable old26 C (unaryBFieldDonorMode q) v u =
          ⟨unaryBFieldDonorMode result.state,result.writeB,result.writeA,result.moveB,result.moveA⟩ := by
      rcases safe with first | continuing
      · subst q; rfl
      · subst q; rfl
    unfold step unaryBFieldSwapLift
    dsimp only
    rw [row x.state (x.tapeA x.headA) (x.tapeB x.headB) safe]
  intro t ht
  induction t with
  | zero => rfl
  | succ j ih =>
    change step (unaryBFieldPaintTable old26 C) (run (unaryBFieldPaintTable old26 C) (unaryBFieldSwapLift c) j)=
      unaryBFieldSwapLift (step (unaryFramePaintTable unaryBFieldDormant C)
        (run (unaryFramePaintTable unaryBFieldDormant C) c j))
    rw [ih (by omega)]
    exact one _ (active j (by omega))

end TwoTapes.Physical.Preparation
