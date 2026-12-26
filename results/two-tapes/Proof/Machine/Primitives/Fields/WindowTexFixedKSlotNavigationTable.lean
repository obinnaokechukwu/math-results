module
public import WindowTexSlotNavPaintMeasuredPass

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Starting at the high end of the protected B short ruler, the current
pass number (one of K compile-time states) selects its physical direction
and swaps the trusted endpoint selectors on alternating passes. -/
def texSlotKNavDirection (pass : Nat) : Motion :=
  if pass%2=0 then .left else .right

def texSlotKNavBegin {b : Nat} (lo hi : Fin b → Bool) (pass : Nat) : Fin b → Bool :=
  if pass%2=0 then hi else lo

def texSlotKNavEnd {b : Nat} (lo hi : Fin b → Bool) (pass : Nat) : Fin b → Bool :=
  if pass%2=0 then lo else hi

/-- Exactly K write passes. A takes one step at a nonlast subpass boundary
and holds on the last cell of the last subpass. B holds at each endpoint
and reverses on the immediately following row. No row refers to m or b
(the runtime number of slots); K alone counts compiled subpass states.
A separate branch after terminal K uses the already physical counter
flag to choose next-slot advance versus frame return. -/
def texSlotKNavTable {a b : Nat} (K : Nat)
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool) : Table (K+1) a b :=
  fun q x y =>
    if active : q.val<K then
      let current := texSlotNavPaintPassTable put (texSlotKNavBegin lo hi q.val)
        (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val)
        (decide (q.val=0)) (decide (q.val+1=K)) (0 : Fin 2) x y
      ⟨if current.state=1 then ⟨q.val+1,Nat.succ_lt_succ active⟩ else q,
        current.writeA,current.writeB,current.moveA,current.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texSlotKNavActiveRow {a b : Nat} (K : Nat)
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (q : Fin (K+1)) (x : Fin a) (y : Fin b) (live : q.val<K) :
    let current := texSlotNavPaintPassTable put (texSlotKNavBegin lo hi q.val)
      (texSlotKNavEnd lo hi q.val) (texSlotKNavDirection q.val)
      (decide (q.val=0)) (decide (q.val+1=K)) (0 : Fin 2) x y
    texSlotKNavTable K put lo hi q x y=
      ⟨if current.state=1 then ⟨q.val+1,Nat.succ_lt_succ live⟩ else q,
        current.writeA,current.writeB,current.moveA,current.moveB⟩ := by
  unfold texSlotKNavTable
  rw [dite_eq_left live]

theorem texSlotKNavTerminalRow {a b : Nat} (K : Nat)
    (put : Fin a → Bool → Bool → Fin a) (lo hi : Fin b → Bool)
    (q : Fin (K+1)) (x : Fin a) (y : Fin b) (done : q.val=K) :
    texSlotKNavTable K put lo hi q x y=⟨q,x,y,.stay,.stay⟩ := by
  have closed : ¬q.val<K := fun bad => Nat.ne_of_lt bad done
  unfold texSlotKNavTable
  rw [dite_eq_right closed]

end TwoTapes.Physical.Preparation
