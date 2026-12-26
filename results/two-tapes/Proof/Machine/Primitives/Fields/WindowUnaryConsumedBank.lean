module

public import WindowUnaryConsumedCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

private theorem unaryCountBankModeVal (onA : Bool) (q : Fin 6) (live : q≠5) :
    (unaryCountBankMode onA q).val = (if onA then 11 else 16) + q.val := by
  unfold unaryCountBankMode
  rw [ite_eq_right live]
  change ((if onA then 11 else 16)+q.val)%21=_
  apply Nat.mod_eq_of_lt
  have l := q.isLt
  cases onA <;> simp <;> omega

theorem unaryCountBankRow {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (onA : Bool) (q : Fin 6)
    (x : Fin a) (y : Fin b) (live : q≠5) :
    let old := (if onA then ab else ba) q x y
    unaryCountTable U ab ba (unaryCountBankMode onA q) x y =
      ⟨unaryCountBankMode onA old.state,old.writeA,old.writeB,old.moveA,old.moveB⟩ := by
  have qlt : q.val<5 := by
    have le := q.isLt
    have ne : q.val≠5 := fun e => live (Fin.ext e)
    omega
  have num := unaryCountBankModeVal onA q live
  have raw : Fin.ofNat 6 q.val=q := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt q.isLt
  cases onA with
  | false =>
    have n : (unaryCountBankMode false q).val=16+q.val := num
    have past : ¬(16+q.val<9) := by omega
    have bank : ¬(16+q.val<11) := by omega
    have second : ¬(16+q.val<16) := by omega
    have base : 16+q.val-16=q.val := by omega
    have falseGuard : ¬((false : Bool)=true) := by decide
    simp only [unaryCountTable,n,ite_eq_right past,ite_eq_right bank,second,
      decide_false,ite_eq_right falseGuard,base,raw]
  | true =>
    have n : (unaryCountBankMode true q).val=11+q.val := num
    have past : ¬(11+q.val<9) := by omega
    have bank : ¬(11+q.val<11) := by omega
    have first : 11+q.val<16 := by omega
    have base : 11+q.val-11=q.val := by omega
    simp only [unaryCountTable,n,ite_eq_right past,ite_eq_right bank,first,
      decide_true,ite_true,base,raw]

theorem unaryCountBankStep {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (onA : Bool) (x : Configuration 6 a b) (live : x.state≠5) :
    step (unaryCountTable U ab ba) (unaryCountBankPose onA x) =
      unaryCountBankPose onA (step (if onA then ab else ba) x) := by
  unfold step unaryCountBankPose
  dsimp only
  rw [unaryCountBankRow U ab ba onA x.state (x.tapeA x.headA) (x.tapeB x.headB) live]

/-- No cut/extra tick when the actual old ruler bank reaches 5. -/
theorem unaryCountBankReplay {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (ab ba : Table 6 a b) (onA : Bool) (seed : Configuration 6 a b) (ticks : Nat)
    (before : ∀ i : Nat, i<ticks → (run (if onA then ab else ba) seed i).state≠5) :
    ∀ i : Nat, i≤ticks →
      run (unaryCountTable U ab ba) (unaryCountBankPose onA seed) i =
        unaryCountBankPose onA (run (if onA then ab else ba) seed i) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ j ih =>
    change step (unaryCountTable U ab ba)
      (run (unaryCountTable U ab ba) (unaryCountBankPose onA seed) j) =
      unaryCountBankPose onA (step (if onA then ab else ba)
        (run (if onA then ab else ba) seed j))
    rw [ih (by omega)]
    exact unaryCountBankStep U ab ba onA _ (before j (by omega))

end TwoTapes.Physical.Preparation
