module

public import WindowUnaryRulerHeaderCore
public import WindowPhysicalUnitRulerCodec

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def rulerTwoBits (lo hi : Bool) : Fin 4 :=
  if lo then (if hi then 3 else 1) else (if hi then 2 else 0)

def rulerLowBit (tag : Fin 4) : Bool := decide (tag.val%2=1)
def rulerHighBit (tag : Fin 4) : Bool := decide (tag.val/2=1)

theorem rulerTwoBitsRead (lo hi : Bool) :
    rulerLowBit (rulerTwoBits lo hi)=lo ∧ rulerHighBit (rulerTwoBits lo hi)=hi := by
  cases lo <;> cases hi <;> decide

/-- Instantiate the new ruler proof with the already checked finite
radix codec, for arbitrary nonempty protected alphabets. The old B
word can contain the entire original unary header and data. -/
def packedRulerDouble (a b : Nat) (positiveA : 0<a) (positiveB : 0<b) :
    RulerDoubleCodec (UnitRulerB a) (UnitRulerB b) b where
  lowA y := rulerLowBit (unitRulerBits y)
  highA y := rulerHighBit (unitRulerBits y)
  lowB y := rulerLowBit (unitRulerBits y)
  highB y := rulerHighBit (unitRulerBits y)
  keptB := let _inputPositiveA := positiveA; unitRulerOld positiveB
  putB y lo hi := unitRulerPack positiveB (unitRulerOld positiveB y) (rulerTwoBits lo hi)
  outLow := by
    intro y lo hi
    rw [(unitRulerPackFields positiveB (unitRulerOld positiveB y) (rulerTwoBits lo hi)).2]
    exact (rulerTwoBitsRead lo hi).1
  outHigh := by
    intro y lo hi
    rw [(unitRulerPackFields positiveB (unitRulerOld positiveB y) (rulerTwoBits lo hi)).2]
    exact (rulerTwoBitsRead lo hi).2
  outKept := by
    intro y lo hi
    exact (unitRulerPackFields positiveB (unitRulerOld positiveB y) (rulerTwoBits lo hi)).1

def packedRulerSeed (a b : Nat) (positiveA : 0<a) (positiveB : 0<b) :
    RulerSingletonSeed (packedRulerDouble a b positiveA positiveB) a where
  keptA := unitRulerOld positiveA
  putA y := unitRulerPack positiveA (unitRulerOld positiveA y) (rulerTwoBits true true)
  low := by
    intro y
    change rulerLowBit (unitRulerBits
      (unitRulerPack positiveA (unitRulerOld positiveA y) (rulerTwoBits true true)))=true
    rw [(unitRulerPackFields positiveA (unitRulerOld positiveA y) (rulerTwoBits true true)).2]
    exact (rulerTwoBitsRead true true).1
  high := by
    intro y
    change rulerHighBit (unitRulerBits
      (unitRulerPack positiveA (unitRulerOld positiveA y) (rulerTwoBits true true)))=true
    rw [(unitRulerPackFields positiveA (unitRulerOld positiveA y) (rulerTwoBits true true)).2]
    exact (rulerTwoBitsRead true true).2
  keep := by
    intro y
    exact (unitRulerPackFields positiveA (unitRulerOld positiveA y) (rulerTwoBits true true)).1

end TwoTapes.Physical.Preparation
