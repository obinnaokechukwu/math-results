module

public import WindowUnaryRulerDoubleCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Appendix A staged same-tape copy, one of its two cross-tape
legs. Only the actual source ruler is consulted. Both destination
ruler bits are overwritten even if dirty; its old projected word
is retained by the concrete writer. Final write stays on both high
cells, and no sentinel is read. -/
def rulerSingleCopyTable {a b p : Nat} (D : RulerDoubleCodec a b p) : Table 2 a b :=
  fun q x y =>
    if q=0 then
      let out := D.putB y (D.lowA x) (D.highA x)
      if D.highA x=true then ⟨1,x,out,.stay,.stay⟩
      else ⟨0,x,out,.right,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- The measured prefix includes the actual final physical write
when t=m. On every measured prefix, all other B cells and the entire
A tape are exactly untouched. -/
structure RulerSingleCopyFrame {a b p : Nat} (D : RulerDoubleCodec a b p) (m t : Nat)
    (c x : Configuration 2 a b) : Prop where
  mode : x.state=(if t=m then 1 else 0)
  atA : x.headA=c.headA+Int.ofNat (min t (m-1))
  atB : x.headB=c.headB+Int.ofNat (min t (m-1))
  heldA : x.tapeA=c.tapeA
  written : ∀ i : Nat, i<t → x.tapeB (c.headB+Int.ofNat i)=
    D.putB (c.tapeB (c.headB+Int.ofNat i)) (decide (i=0)) (decide (i+1=m))
  exterior : ∀ z : Int, (∀ i : Nat, i<t → z≠c.headB+Int.ofNat i) → x.tapeB z=c.tapeB z

end TwoTapes.Physical.Preparation
