module

public import WindowUnaryPainterContCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- The B observation is the actual low mark of the already authored
L ruler. A owns a separate fresh/reused ruler component; its old
endpoint bits are not consulted. -/
structure UnaryFramePaintCodec (a b p : Nat) where
  lowB : Fin b → Bool
  lowA : Fin a → Bool
  highA : Fin a → Bool
  keepA : Fin a → Fin p
  stampA : Fin a → Bool → Bool → Fin a
  wroteLow : ∀ x low high, lowA (stampA x low high)=low
  wroteHigh : ∀ x low high, highA (stampA x low high)=high
  wroteKeep : ∀ x low high, keepA (stampA x low high)=keepA x

def unaryFramePaintOldMode (q : Fin 24) : Fin 26 := ⟨q.val,by have p := q.isLt; omega⟩

def unaryFramePaintOldCfg {a b : Nat} (c : Configuration 24 a b) : Configuration 26 a b :=
  ⟨unaryFramePaintOldMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Extend the real unpadded high-reanchor machine. q21 itself is the
first writing row; q24 continues the B-high→B-low scan. There is no
free jump, sentinel, hand-fed fresh A guide, or setup tick. q25 holds. -/
def unaryFramePaintTable {a b p : Nat}
    (old24 : Table 24 a b) (C : UnaryFramePaintCodec a b p) : Table 26 a b :=
  fun q x y =>
    if q=21 ∨ q=24 then
      let lo := decide (q=21)
      let hi := C.lowB y
      let z := C.stampA x lo hi
      if hi=true then ⟨25,z,y,.stay,.stay⟩
      else ⟨24,z,y,.right,.left⟩
    else if h : q.val<24 then
      let row := old24 ⟨q.val,h⟩ x y
      ⟨unaryFramePaintOldMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

end TwoTapes.Physical.Preparation
