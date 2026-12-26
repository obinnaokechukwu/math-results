module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

def unaryPainterOldMode (q : Fin 21) : Fin 24 :=
  ⟨q.val,by have inside := q.isLt; omega⟩

def unaryPainterOldCfg {a b : Nat} (c : Configuration 21 a b) : Configuration 24 a b :=
  ⟨unaryPainterOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Preserve old rows exactly until the original first q9. On that
state, walk B to its freshly written right ruler mark. q21 is the
confirmed high mark. Optional q21→22→23 literally moves two cells
right for the legacy painter ingress; the theorems require custody.
With padding disabled, q21 holds and never enters those cells. -/
def unaryPainterContTable {a b : Nat}
    (old : Table 21 a b) (isHigh : Fin b → Bool) (pad : Bool) : Table 24 a b :=
  fun q x y =>
    if q=9 then
      if isHigh y=true then ⟨21,x,y,.stay,.stay⟩ else ⟨9,x,y,.stay,.right⟩
    else if h : q.val<21 then
      let row := old ⟨q.val,h⟩ x y
      ⟨unaryPainterOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else if pad=true ∧ q=21 then ⟨22,x,y,.stay,.right⟩
    else if pad=true ∧ q=22 then ⟨23,x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

def unaryPainterOffset (R : Int) (n : Nat) : Int := R+Int.ofNat n

end TwoTapes.Physical.Preparation
