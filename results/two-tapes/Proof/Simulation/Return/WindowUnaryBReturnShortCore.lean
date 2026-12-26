module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

def unaryBReturnShortOldMode (q : Fin 29) : Fin 102 := ⟨q.val,by have h := q.isLt; omega⟩
def unaryBReturnShortNewMode (q : Fin 73) : Fin 102 := ⟨29+q.val,by have h := q.isLt; omega⟩

def unaryBReturnShortOldCfg {a b : Nat} (c : Configuration 29 a b) : Configuration 102 a b :=
  ⟨unaryBReturnShortOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def unaryBReturnShortNewCfg {a b : Nat} (c : Configuration 73 a b) : Configuration 102 a b :=
  ⟨unaryBReturnShortNewMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Alternative continuation from the verified original q9: while
both hands are still at the original unary/header anchors, pay one
stationary tick to the genuine short author. This is not the q21
painter branch; it cannot dispatch both commands from q9. -/
def unaryBReturnShortTable {a b : Nat}
    (old : Table 29 a b) (suffix : Table 73 a b) : Table 102 a b :=
  fun q x y =>
    if q=28 then ⟨unaryBReturnShortNewMode 0,x,y,.stay,.stay⟩
    else if h : q.val<29 then
      let row := old ⟨q.val,h⟩ x y
      ⟨unaryBReturnShortOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      let row := suffix (Fin.ofNat 73 (q.val-29)) x y
      ⟨unaryBReturnShortNewMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

end TwoTapes.Physical.Preparation
