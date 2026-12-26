module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

def unaryBReturnOldMode (q : Fin 28) : Fin 29 :=
  ⟨q.val,by have h := q.isLt; omega⟩

def unaryBReturnOldCfg {a b : Nat} (c : Configuration 28 a b) : Configuration 29 a b :=
  ⟨unaryBReturnOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Extend the actual B navigation stripe controller (first q27).
Use precisely its fresh B low marker to return. q28 confirms low;
no extra boundary cell or synthetic original entry pose. -/
def unaryBReturnTable {a b : Nat} (old : Table 28 a b) (isLow : Fin b → Bool) : Table 29 a b :=
  fun q x y =>
    if q=27 then
      if isLow y=true then ⟨28,x,y,.stay,.stay⟩
      else ⟨27,x,y,.stay,.left⟩
    else if h : q.val<28 then
      let row := old ⟨q.val,h⟩ x y
      ⟨unaryBReturnOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

end TwoTapes.Physical.Preparation
