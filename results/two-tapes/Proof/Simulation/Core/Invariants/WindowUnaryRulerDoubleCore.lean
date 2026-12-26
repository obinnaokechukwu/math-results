module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Scratch ruler bits are separate from both payload and the real
unary header. putB overwrites both old ruler bits on the addressed
cell, retaining all caller-selected protected fields. -/
structure RulerDoubleCodec (a b p : Nat) where
  lowA : Fin a → Bool
  highA : Fin a → Bool
  lowB : Fin b → Bool
  highB : Fin b → Bool
  keptB : Fin b → Fin p
  putB : Fin b → Bool → Bool → Fin b
  outLow : ∀ x lo hi, lowB (putB x lo hi)=lo
  outHigh : ∀ x lo hi, highB (putB x lo hi)=hi
  outKept : ∀ x lo hi, keptB (putB x lo hi)=keptB x

/-- App A, Double a ruler. No width is present in finite control.
0 first stream; 1 one-cell B bridge; 2 measured A rewind; 3 second
stream; 4 jointly rewind; 5 both real low marks confirmed. -/
def rulerDoubleTable {a b p : Nat} (D : RulerDoubleCodec a b p) : Table 6 a b :=
  fun q x y => match q.val with
  | 0 =>
    let out := D.putB y (D.lowA x) false
    if D.highA x=true then ⟨1,x,out,.stay,.stay⟩
    else ⟨0,x,out,.right,.right⟩
  | 1 => ⟨2,x,y,.stay,.right⟩
  | 2 =>
    if D.lowA x=true then ⟨3,x,y,.stay,.stay⟩
    else ⟨2,x,y,.left,.stay⟩
  | 3 =>
    let out := D.putB y false (D.highA x)
    if D.highA x=true then ⟨4,x,out,.stay,.stay⟩
    else ⟨3,x,out,.right,.right⟩
  | 4 =>
    if D.lowA x=true ∧ D.lowB y=true then ⟨5,x,y,.stay,.stay⟩
    else ⟨4,x,y,if D.lowA x=true then .stay else .left,
      if D.lowB y=true then .stay else .left⟩
  | _ => ⟨q,x,y,.stay,.stay⟩

def rulerSourceCertified {s a b p : Nat} (D : RulerDoubleCodec a b p) (h : Nat)
    (c : Configuration s a b) : Prop :=
  (∀ i : Nat, i<h → D.lowA (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) ∧
  (∀ i : Nat, i<h → D.highA (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=h))

def rulerDoubleCost (h : Nat) : Nat := 5*h+1

/-- Exact earlier complete writing pattern, before the final rewind.
The first block clears high bits, the second clears low bits. -/
def rulerDoubleImage {s a b p : Nat} (D : RulerDoubleCodec a b p)
    (h : Nat) (start out : Configuration s a b) : Prop :=
  (∀ i : Nat, i<2*h →
    out.tapeB (start.headB+Int.ofNat i)=
      D.putB (start.tapeB (start.headB+Int.ofNat i)) (decide (i=0)) (decide (i+1=2*h))) ∧
  (∀ z : Int, (∀ i : Nat, i<2*h → z≠start.headB+Int.ofNat i) →
    out.tapeB z=start.tapeB z)

end TwoTapes.Physical.Preparation
