module

public import WindowUnaryConsumedCore
public import WindowUnaryConsumedBudget

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Prepared singleton writers must really author both bits on the
correct tape; merely saying which tape is active is not a guide. -/
structure UnaryCountRulerView {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb) where
  lowA : Fin a → Bool
  highA : Fin a → Bool
  lowB : Fin b → Bool
  highB : Fin b → Bool
  seedA : ∀ x, lowA (U.singleA x)=true ∧ highA (U.singleA x)=true
  seedB : ∀ y, lowB (U.singleB y)=true ∧ highB (U.singleB y)=true

def unaryCountRulerPresent {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (onA : Bool) (h : Nat)
    (A B : Int) (ta : Int → Fin a) (tb : Int → Fin b) : Prop :=
  if onA then
    ∀ i : Nat, i<h →
      V.lowA (ta (unaryCountAddress A i))=decide (i=0) ∧
      V.highA (ta (unaryCountAddress A i))=decide (i+1=h)
  else
    ∀ i : Nat, i<h →
      V.lowB (tb (unaryCountAddress B i))=decide (i=0) ∧
      V.highB (tb (unaryCountAddress B i))=decide (i+1=h)

def unaryCountDoubleTicks (h : Nat) : Nat := 5*h+1

/-- Local six-state bank interface; the object is a proof about the
literal submitted transition tables, never a promise of a global
scheduler output. The source has h leased cells; destination has
2*h. Original tape projections (and B's count bit) are protected. -/
def unaryCountLocalBankLaw {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (ab ba : Table 6 a b) : Prop :=
  ∀ (onA : Bool) (h : Nat) (c : Configuration 6 a b),
    0<h → c.state=0 →
    unaryCountRulerPresent V onA h c.headA c.headB c.tapeA c.tapeB →
    ∀ (ownsA ownsB scratchA scratchB : Int → Prop),
      (∀ i : Nat, i<(if onA then h else 2*h) → ownsA (unaryCountAddress c.headA i)) →
      (∀ i : Nat, i<(if onA then 2*h else h) → ownsB (unaryCountAddress c.headB i)) →
      (∀ i : Nat, i<2*h → (if onA then scratchB (unaryCountAddress c.headB i)
        else scratchA (unaryCountAddress c.headA i))) →
      let r := run (if onA then ab else ba) c
      let n := unaryCountDoubleTicks h
      let x := r n
      (∀ t : Nat, t<n → (r t).state≠5) ∧
      (∀ t : Nat, t≤n →
        (∃ i : Nat, i<(if onA then h else 2*h) ∧ (r t).headA=unaryCountAddress c.headA i) ∧
        (∃ i : Nat, i<(if onA then 2*h else h) ∧ (r t).headB=unaryCountAddress c.headB i) ∧
        (∀ z : Int, U.keepA ((r t).tapeA z)=U.keepA (c.tapeA z)) ∧
        (∀ z : Int, U.keepB ((r t).tapeB z)=U.keepB (c.tapeB z)) ∧
        (∀ z : Int, U.consumed ((r t).tapeB z)=U.consumed (c.tapeB z)) ∧
        (∀ z : Int, (r t).tapeA z≠c.tapeA z → !onA=true ∧ scratchA z) ∧
        (∀ z : Int, (r t).tapeB z≠c.tapeB z → onA=true ∧ scratchB z)) ∧
      x.state=5 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧
      unaryCountRulerPresent V (!onA) (2*h) c.headA c.headB x.tapeA x.tapeB

def unaryCountReady {a b pa pb : Nat} {U : UnaryCountCodec a b pa pb}
    (V : UnaryCountRulerView U) (A B : Int) (s j : Nat)
    (x : Configuration 21 a b) : Prop :=
  x.state=unaryCountPick (unaryCountLiveSide s j) ∧ x.headA=A ∧ x.headB=B ∧
  unaryCountHeader U x.tapeB B s ∧ unaryCountProgress U x.tapeB B s j ∧
  unaryCountRulerPresent V (unaryCountLiveSide s j) (2^j) A B x.tapeA x.tapeB

def unaryCountRoundTicks (j : Nat) : Nat := (2*j+2) + unaryCountDoubleTicks (2^j)

def unaryCountEpochAt (s : Nat) : Nat → Nat
  | 0 => 2*s
  | j+1 => unaryCountEpochAt s j + unaryCountRoundTicks j

def unaryCountCompleteAt (s : Nat) : Nat := unaryCountEpochAt s s + 2*s

end TwoTapes.Physical.Preparation
