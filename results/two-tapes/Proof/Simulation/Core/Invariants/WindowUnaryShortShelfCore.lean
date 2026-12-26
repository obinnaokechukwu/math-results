module

public import WindowUnaryRulerPackedCodec

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Old B word underneath an independent active/spare digit and an
independent first/last digit. This is the inner short shelf; the
separately authored long navigation shelf remains a different track. -/
abbrev UnaryShortShelfB (b : Nat) := UnitRulerB (UnitRulerB b)

theorem unaryShortShelfInnerPositive (b : Nat) (word : 0<b) : 0<UnitRulerB b := by
  unfold UnitRulerB
  omega

def unaryShortShelfPack {b : Nat} (word : 0<b) (raw : Fin b) (work ends : Fin 4) :
    Fin (UnaryShortShelfB b) :=
  unitRulerPack (unaryShortShelfInnerPositive b word) (unitRulerPack word raw work) ends

def unaryShortShelfInner {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b)) :
    Fin (UnitRulerB b) :=
  unitRulerOld (unaryShortShelfInnerPositive b word) w

def unaryShortShelfOld {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b)) : Fin b :=
  unitRulerOld word (unaryShortShelfInner word w)

def unaryShortShelfActive {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b)) : Bool :=
  rulerLowBit (unitRulerBits (unaryShortShelfInner word w))

def unaryShortShelfFirst {b : Nat} (w : Fin (UnaryShortShelfB b)) : Bool :=
  rulerLowBit (unitRulerBits w)

def unaryShortShelfLast {b : Nat} (w : Fin (UnaryShortShelfB b)) : Bool :=
  rulerHighBit (unitRulerBits w)

/-- Old writes replace the old word only; both short digits stay
bit-for-bit unchanged, including their spare bit. -/
def unaryShortShelfReplace {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b))
    (raw : Fin b) : Fin (UnaryShortShelfB b) :=
  unaryShortShelfPack word raw (unitRulerBits (unaryShortShelfInner word w)) (unitRulerBits w)

/-- Short writes update only the three short fields, not the old
word (including its actual consumed flag) or the spare bit. -/
def unaryShortShelfStamp {b : Nat} (word : 0<b) (w : Fin (UnaryShortShelfB b))
    (active first last : Bool) : Fin (UnaryShortShelfB b) :=
  unaryShortShelfPack word (unaryShortShelfOld word w)
    (rulerTwoBits active (rulerHighBit (unitRulerBits (unaryShortShelfInner word w)))) (rulerTwoBits first last)

end TwoTapes.Physical.Preparation
