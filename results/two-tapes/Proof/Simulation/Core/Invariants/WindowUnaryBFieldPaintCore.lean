module

public import WindowUnaryFramePaintCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

def unaryBFieldOldMode (q : Fin 26) : Fin 28 :=
  ⟨q.val,by have h := q.isLt; omega⟩

def unaryBFieldOldCfg {a b : Nat} (c : Configuration 26 a b) : Configuration 28 a b :=
  ⟨unaryBFieldOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def unaryBFieldDonorMode (q : Fin 26) : Fin 28 :=
  if q=21 then 25 else if q=24 then 26 else 27

/-- Physical orientation swap for the actual local paint donor.
Fin26 local 21/24 stamp then continue; 25 terminates at new q27. -/
def unaryBFieldSwapLift {a b : Nat} (c : Configuration 26 b a) : Configuration 28 a b :=
  ⟨unaryBFieldDonorMode c.state,c.tapeB,c.tapeA,c.headB,c.headA⟩

def unaryBFieldDormant {a b : Nat} : Table 24 a b :=
  fun q x y => ⟨q,x,y,.stay,.stay⟩

/-- Literal continuation of the real q25 cutoff. Reuse the actual
measured painter on exchanged tapes, with a B navigation stamp (not
an implicit reuse of the previous B ruler bits) and A low as source.
q25 writes the first real B cell; no mode-switch tick. -/
def unaryBFieldPaintTable {a b p : Nat}
    (old26 : Table 26 a b) (C : UnaryFramePaintCodec b a p) : Table 28 a b :=
  fun q x y =>
    if q=25 ∨ q=26 then
      let donorMode : Fin 26 := if q=25 then 21 else 24
      let row := unaryFramePaintTable unaryBFieldDormant C donorMode y x
      ⟨unaryBFieldDonorMode row.state,row.writeB,row.writeA,row.moveB,row.moveA⟩
    else if h : q.val<26 then
      let row := old26 ⟨q.val,h⟩ x y
      ⟨unaryBFieldOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

end TwoTapes.Physical.Preparation
