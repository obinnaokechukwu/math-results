module
public import WindowUnaryLiteralShortCopy

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original q29→q50 state-budget convention, for the separately
implemented literal unary-copy rows. States below 21 are the live
copy pass until the picker is reached; 21 is the first declared
downstream mode. Downstream rows are not used in the copy proof. -/
def literalShortCopyMode (q : Fin 21) : Fin 73 :=
  if q=4 ∨ q=5 then 21 else ⟨q.val,by have h := q.isLt; omega⟩

def literalShortCopyEmbed {a b : Nat} (c : Configuration 21 a b) : Configuration 73 a b :=
  ⟨literalShortCopyMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def literalShortCopyInstall {a b : Nat} (author : Table 21 a b) (downstream : Table 73 a b) :
    Table 73 a b := fun q x y =>
  if h : q.val<21 then
    let row := author ⟨q.val,h⟩ x y
    ⟨literalShortCopyMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
  else downstream q x y

theorem literalShortCopyInstalledReplay {a b : Nat} (T : Table 21 a b) (rest : Table 73 a b)
    (c : Configuration 21 a b) (finish : Nat)
    (live : ∀ t<finish, (run T c t).state.val<4) :
    ∀ t≤finish, run (literalShortCopyInstall T rest) (literalShortCopyEmbed c) t=
      literalShortCopyEmbed (run T c t) := by
  have row (q : Fin 21) (safe : q.val<4) (x : Fin a) (y : Fin b) :
      let o := T q x y
      literalShortCopyInstall T rest (literalShortCopyMode q) x y =
        ⟨literalShortCopyMode o.state,o.writeA,o.writeB,o.moveA,o.moveB⟩ := by
    have noPick : ¬(q=4 ∨ q=5) := by
      intro h
      rcases h with h | h
      · have hv := congrArg (fun z : Fin 21 => z.val) h
        change q.val=4 at hv
        omega
      · have hv := congrArg (fun z : Fin 21 => z.val) h
        change q.val=5 at hv
        omega
    have mode : (literalShortCopyMode q).val=q.val := by
      unfold literalShortCopyMode
      rw [ite_eq_right noPick]
    have space : (literalShortCopyMode q).val<21 := mode.symm ▸ q.isLt
    have oldMode : (⟨(literalShortCopyMode q).val,space⟩ : Fin 21)=q := Fin.ext mode
    unfold literalShortCopyInstall
    dsimp only
    rw [dite_eq_left space,oldMode]
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run T c t
    change step (literalShortCopyInstall T rest)
      (run (literalShortCopyInstall T rest) (literalShortCopyEmbed c) t)=literalShortCopyEmbed (step T x)
    rw [ih (by omega)]
    change step (literalShortCopyInstall T rest) (literalShortCopyEmbed x)=literalShortCopyEmbed (step T x)
    unfold step literalShortCopyEmbed
    dsimp only
    rw [row x.state (live t (by omega)) (x.tapeA x.headA) (x.tapeB x.headB)]

end TwoTapes.Physical.Preparation
