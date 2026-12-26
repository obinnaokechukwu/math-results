module

public import WindowUnaryRulerDoubleCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Representation choice at the call entrance: the protected
header has an actual start bit and s consecutive unary tokens,
followed by a non-token. Both observers factor through keptB. -/
def rulerUnaryHeader {q a b p : Nat} (D : RulerDoubleCodec a b p)
    (headerStart token : Fin p → Bool) (s : Nat) (c : Configuration q a b) : Prop :=
  headerStart (D.keptB (c.tapeB c.headB))=true ∧
  (∀ i : Nat, i<s → token (D.keptB (c.tapeB (c.headB+Int.ofNat i)))=true) ∧
  token (D.keptB (c.tapeB (c.headB+Int.ofNat s)))=false

structure RulerSingletonSeed {a b p : Nat} (D : RulerDoubleCodec a b p) (pa : Nat) where
  keptA : Fin a → Fin pa
  putA : Fin a → Fin a
  low : ∀ x, D.lowA (putA x)=true
  high : ∀ x, D.highA (putA x)=true
  keep : ∀ x, keptA (putA x)=keptA x

def unaryRulerLiftMode (q : Fin 6) : Fin 7 := Fin.ofNat 7 (q.val+1)

def unaryRulerLift {a b : Nat} (c : Configuration 6 a b) : Configuration 7 a b :=
  ⟨unaryRulerLiftMode c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Initial A and B ruler anchors are specifically these entry
coordinates on separate scratch tracks. A positive first unary
token authorizes precisely the initial singleton, not any guess
about the total number of doublings. -/
def unaryRulerFirstTable {a b p pa : Nat} (D : RulerDoubleCodec a b p)
    (S : RulerSingletonSeed D pa) (headerStart token : Fin p → Bool) : Table 7 a b :=
  fun q x y =>
    if q=0 then
      if headerStart (D.keptB y)=true ∧ token (D.keptB y)=true then
        ⟨1,S.putA x,y,.stay,.stay⟩
      else ⟨0,x,y,.stay,.stay⟩
    else
      let row := rulerDoubleTable D (Fin.ofNat 6 (q.val-1)) x y
      ⟨unaryRulerLiftMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

end TwoTapes.Physical.Preparation
