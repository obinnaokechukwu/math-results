module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Independent orientations for the source and destination streams. -/
inductive CopyDirection
  | forward | reverse
  deriving DecidableEq

def CopyDirection.motion : CopyDirection → Motion
  | .forward => .right
  | .reverse => .left

def CopyDirection.column (direction : CopyDirection) (root : Int) (i : Nat) : Int :=
  match direction with
  | .forward => root+Int.ofNat i
  | .reverse => root-Int.ofNat i

/-- Final-column bits are physically observed symbols independent of
the payload. The frame projection can pack unmodified fields. -/
structure CopyCodec (a b p h : Nat) where
  lastA : Fin a → Bool
  lastB : Fin b → Bool
  payloadA : Fin a → Fin p
  payloadB : Fin b → Fin p
  protectedA : Fin a → Fin h
  putA : Fin a → Fin p → Fin a
  putPayload : ∀ x w, payloadA (putA x w)=w
  putProtected : ∀ x w, protectedA (putA x w)=protectedA x
  putLast : ∀ x w, lastA (putA x w)=lastA x

/-- Constant finite control, independent of n, b, k, or L.
0 is copying, 1 is done, and 2 is a quiet mismatch. The final
actual write stays on the final real cells; there is no sentinel. -/
def orientedCopyTable {a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) : Table 3 a b := fun q x y =>
  if q=0 then
    if codec.lastA x=codec.lastB y then
      if codec.lastB y=true then
        ⟨1,codec.putA x (codec.payloadB y),y,.stay,.stay⟩
      else
        ⟨0,codec.putA x (codec.payloadB y),y,dest.motion,source.motion⟩
    else ⟨2,x,y,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- Data comes from the actual corresponding physical source. A
symbols outside the written prefix and every B symbol are held. -/
structure OrientedCopyFrame {s a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) (n t : Nat)
    (start x : Configuration s a b) : Prop where
  headA : x.headA=dest.column start.headA (min t (n-1))
  headB : x.headB=source.column start.headB (min t (n-1))
  holdB : x.tapeB=start.tapeB
  written : ∀ i : Nat, i<t →
    codec.payloadA (x.tapeA (dest.column start.headA i))=
      codec.payloadB (start.tapeB (source.column start.headB i))
  heldA : ∀ z : Int, codec.protectedA (x.tapeA z)=codec.protectedA (start.tapeA z)
  tags : ∀ z : Int, codec.lastA (x.tapeA z)=codec.lastA (start.tapeA z)
  exterior : ∀ z : Int, (∀ i : Nat, i<t → z≠dest.column start.headA i) →
    x.tapeA z=start.tapeA z

/-- Only real cells in the finite spans, no one-past sentinels. -/
def OrientedCopyEndpoints {s a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) (n : Nat) (c : Configuration s a b) : Prop :=
  (∀ i : Nat, i<n → codec.lastA (c.tapeA (dest.column c.headA i))=decide (i+1=n)) ∧
  (∀ i : Nat, i<n → codec.lastB (c.tapeB (source.column c.headB i))=decide (i+1=n))

def liftOrientedCopyCfg {s a b : Nat} (code : Fin 3 → Fin s) (c : Configuration 3 a b) :
    Configuration s a b :=
  ⟨code c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

def liftOrientedCopyRow {s a b : Nat} (code : Fin 3 → Fin s) (i : Instruction 3 a b) :
    Instruction s a b :=
  ⟨code i.state,i.writeA,i.writeB,i.moveA,i.moveB⟩

end TwoTapes.Physical.Preparation
