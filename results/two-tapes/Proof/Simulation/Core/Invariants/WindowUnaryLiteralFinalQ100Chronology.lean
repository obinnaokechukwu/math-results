module
public import WindowUnaryLiteralPackedShortCycleFromQ50

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Finite unchanged old prefix until the true q100 halt boundary.
A single stationary edge at that boundary enters the 14-state
saturated tail. No machine state space depends on s or m. -/
def literalFinalPrefixMode (q : Fin 102) : Fin 116 :=
  ⟨q.val,by have h := q.isLt; omega⟩

def literalFinalSuffixMode (q : Fin 14) : Fin 116 :=
  ⟨102+q.val,by have h := q.isLt; omega⟩

def literalFinalPrefixCfg {a b : Nat} (c : Configuration 102 a b) : Configuration 116 a b :=
  ⟨literalFinalPrefixMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def literalFinalSuffixCfg {a b : Nat} (c : Configuration 14 a b) : Configuration 116 a b :=
  ⟨literalFinalSuffixMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def literalFinalQ100Table {a b : Nat}
    (old : Table 102 a b) (tail : Table 14 a b) : Table 116 a b :=
  fun q x y =>
    if q=100 then ⟨102,x,y,.stay,.stay⟩
    else if h : q.val<102 then
      let row := old ⟨q.val,h⟩ x y
      ⟨literalFinalPrefixMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      let row := tail (Fin.ofNat 14 (q.val-102)) x y
      ⟨literalFinalSuffixMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

theorem literalFinalQ100Chronology {a b : Nat}
    (old : Table 102 a b) (tail : Table 14 a b)
    (c : Configuration 102 a b) (first : Nat)
    (earlier : ∀ t<first, (run old c t).state≠100)
    (hit : (run old c first).state=100) :
    let T := literalFinalQ100Table old tail
    let R := run T (literalFinalPrefixCfg c)
    let x := run old c first
    let t₀ : Configuration 14 a b := ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
    (∀ t≤first, R t=literalFinalPrefixCfg (run old c t)) ∧
    ∀ j, R (first+1+j)=literalFinalSuffixCfg (run tail t₀ j) := by
  intro T R x t₀
  have hold {n : Nat} (u : Int → Fin n) (z : Int) : overwrite u z (u z)=u := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have oldStep (z : Configuration 102 a b) (safe : z.state≠100) :
      step T (literalFinalPrefixCfg z)=literalFinalPrefixCfg (step old z) := by
    have neq : literalFinalPrefixMode z.state≠100 := by
      intro eq
      exact safe (Fin.ext (congrArg (fun u : Fin 116 => u.val) eq))
    have ready : (literalFinalPrefixMode z.state).val<102 := z.state.isLt
    have repack : (⟨(literalFinalPrefixMode z.state).val,ready⟩ : Fin 102)=z.state := rfl
    have row : T (literalFinalPrefixMode z.state) (z.tapeA z.headA) (z.tapeB z.headB)=
        let r₀ := old z.state (z.tapeA z.headA) (z.tapeB z.headB)
        ⟨literalFinalPrefixMode r₀.state,r₀.writeA,r₀.writeB,r₀.moveA,r₀.moveB⟩ := by
      unfold T literalFinalQ100Table
      rw [ite_eq_right neq,dite_eq_left ready,repack]
    unfold step literalFinalPrefixCfg
    dsimp only
    rw [row]
  have replayPrefix (t : Nat) (ht : t≤first) : R t=literalFinalPrefixCfg (run old c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change step T (R t)=literalFinalPrefixCfg (step old (run old c t))
      rw [ih (by omega)]
      exact oldStep _ (earlier t (by omega))
  have entered : R (first+1)=literalFinalSuffixCfg t₀ := by
    change step T (R first)=_
    rw [replayPrefix first (Nat.le_refl _)]
    change step T (literalFinalPrefixCfg x)=_
    have mode : literalFinalPrefixMode x.state=100 := Fin.ext (congrArg (fun u : Fin 102 => u.val) hit)
    have row : T (literalFinalPrefixMode x.state) (x.tapeA x.headA) (x.tapeB x.headB)=
        ⟨102,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
      unfold T literalFinalQ100Table
      rw [ite_eq_left mode]
    unfold step literalFinalPrefixCfg literalFinalSuffixCfg
    dsimp only
    rw [row,hold,hold]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have tailStep (z : Configuration 14 a b) :
      step T (literalFinalSuffixCfg z)=literalFinalSuffixCfg (step tail z) := by
    have above : ¬(literalFinalSuffixMode z.state).val<102 := by
      change ¬(102+z.state.val<102)
      omega
    have neq : literalFinalSuffixMode z.state≠100 := by
      intro bad
      have eq := congrArg (fun u : Fin 116 => u.val) bad
      change 102+z.state.val=100 at eq
      omega
    have sub : (literalFinalSuffixMode z.state).val-102=z.state.val := by
      change 102+z.state.val-102=z.state.val
      omega
    have repack : Fin.ofNat 14 z.state.val=z.state := Fin.ext (Nat.mod_eq_of_lt z.state.isLt)
    have row : T (literalFinalSuffixMode z.state) (z.tapeA z.headA) (z.tapeB z.headB)=
        let r₀ := tail z.state (z.tapeA z.headA) (z.tapeB z.headB)
        ⟨literalFinalSuffixMode r₀.state,r₀.writeA,r₀.writeB,r₀.moveA,r₀.moveB⟩ := by
      unfold T literalFinalQ100Table
      rw [ite_eq_right neq,dite_eq_right above,sub,repack]
    unfold step literalFinalSuffixCfg
    dsimp only
    rw [row]
  refine ⟨replayPrefix,?_⟩
  intro j
  induction j with
  | zero => exact entered
  | succ j ih =>
    change step T (R (first+1+j))=literalFinalSuffixCfg (step tail (run tail t₀ j))
    rw [ih]
    exact tailStep _

end TwoTapes.Physical.Preparation
