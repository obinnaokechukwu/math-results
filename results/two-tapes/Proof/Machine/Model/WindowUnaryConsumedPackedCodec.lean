module

public import WindowUnaryConsumedCore
public import WindowUnaryRulerPackedCodec

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

abbrev ConsumedPackedA (a : Nat) := UnitRulerB a
abbrev ConsumedPackedB (b : Nat) := UnitRulerB (UnitRulerB b)

theorem consumedInnerPositive (b : Nat) (hb : 0<b) : 0<UnitRulerB b := by
  unfold UnitRulerB
  omega

def consumedPackedInner {b : Nat} (hb : 0<b) (y : Fin (ConsumedPackedB b)) :
    Fin (UnitRulerB b) :=
  unitRulerOld (consumedInnerPositive b hb) y

def consumedPackedKeepB {b : Nat} (hb : 0<b) (y : Fin (ConsumedPackedB b)) : Fin b :=
  unitRulerOld hb (consumedPackedInner hb y)

def consumedPackedCount {b : Nat} (hb : 0<b) (y : Fin (ConsumedPackedB b)) : Bool :=
  rulerLowBit (unitRulerBits (consumedPackedInner hb y))

/-- Change exactly the inner count bit. Retain the independent inner
spare, the outer two ruler bits, and the whole protected header/data. -/
def consumedPackedMark {b : Nat} (hb : 0<b)
    (y : Fin (ConsumedPackedB b)) (v : Bool) : Fin (ConsumedPackedB b) :=
  let inner := consumedPackedInner hb y
  let updated := unitRulerPack hb (unitRulerOld hb inner)
    (rulerTwoBits v (rulerHighBit (unitRulerBits inner)))
  unitRulerPack (consumedInnerPositive b hb) updated (unitRulerBits y)

theorem consumedPackedMarkOuter {b : Nat} (hb : 0<b)
    (y : Fin (ConsumedPackedB b)) (v : Bool) :
    unitRulerBits (consumedPackedMark hb y v)=unitRulerBits y := by
  exact (unitRulerPackFields (consumedInnerPositive b hb) _ _).2

theorem consumedPackedMarkInner {b : Nat} (hb : 0<b)
    (y : Fin (ConsumedPackedB b)) (v : Bool) :
    consumedPackedInner hb (consumedPackedMark hb y v)=
      unitRulerPack hb (consumedPackedKeepB hb y)
        (rulerTwoBits v (rulerHighBit (unitRulerBits (consumedPackedInner hb y)))) := by
  exact (unitRulerPackFields (consumedInnerPositive b hb) _ _).1

theorem consumedPackedMarkFields {b : Nat} (hb : 0<b)
    (y : Fin (ConsumedPackedB b)) (v : Bool) :
    consumedPackedKeepB hb (consumedPackedMark hb y v)=consumedPackedKeepB hb y ∧
    consumedPackedCount hb (consumedPackedMark hb y v)=v ∧
    rulerHighBit (unitRulerBits (consumedPackedInner hb (consumedPackedMark hb y v)))=
      rulerHighBit (unitRulerBits (consumedPackedInner hb y)) := by
  let spare := rulerHighBit (unitRulerBits (consumedPackedInner hb y))
  have fields := unitRulerPackFields hb (consumedPackedKeepB hb y) (rulerTwoBits v spare)
  have bits := rulerTwoBitsRead v spare
  refine ⟨?_,?_,?_⟩
  · unfold consumedPackedKeepB
    rw [consumedPackedMarkInner]
    exact fields.1
  · unfold consumedPackedCount
    rw [consumedPackedMarkInner,fields.2]
    exact bits.1
  · rw [consumedPackedMarkInner,fields.2]
    exact bits.2

def consumedPackedSeedB {b : Nat} (hb : 0<b)
    (y : Fin (ConsumedPackedB b)) : Fin (ConsumedPackedB b) :=
  unitRulerPack (consumedInnerPositive b hb) (consumedPackedInner hb y) (rulerTwoBits true true)

theorem consumedPackedSeedBInner {b : Nat} (hb : 0<b) (y : Fin (ConsumedPackedB b)) :
    consumedPackedInner hb (consumedPackedSeedB hb y)=consumedPackedInner hb y :=
  (unitRulerPackFields (consumedInnerPositive b hb) _ _).1

/-- A concrete finite protected alphabet layer for the actual
scheduler. The three supplied observers read only the original B
word (caller-owned token, first and last), not its scratch tracks. -/
def packedUnaryCount (a b : Nat) (ha : 0<a) (hb : 0<b)
    (token first last : Fin b → Bool) : UnaryCountCodec (ConsumedPackedA a) (ConsumedPackedB b) a b where
  keepA := unitRulerOld ha
  keepB := consumedPackedKeepB hb
  token := token
  first := first
  last := last
  consumed := consumedPackedCount hb
  putCount := consumedPackedMark hb
  countRead y v := (consumedPackedMarkFields hb y v).2.1
  countKeep y v := (consumedPackedMarkFields hb y v).1
  singleA y := unitRulerPack ha (unitRulerOld ha y) (rulerTwoBits true true)
  singleB := consumedPackedSeedB hb
  seedKeepA y := (unitRulerPackFields ha _ _).1
  seedKeepB := by intro y; unfold consumedPackedKeepB; rw [consumedPackedSeedBInner]
  seedCount := by intro y; unfold consumedPackedCount; rw [consumedPackedSeedBInner]

/-- Both actual bank constructors use the same outer two ruler bits.
The A→B bank's old-word projection is the entire B inner word,
including both the protected caller bits and the new consumed flag. -/
def consumedPackedAB (a b : Nat) (ha : 0<a) (hb : 0<b) :
    RulerDoubleCodec (ConsumedPackedA a) (ConsumedPackedB b) (UnitRulerB b) :=
  packedRulerDouble a (UnitRulerB b) ha (consumedInnerPositive b hb)

def consumedPackedBA (a b : Nat) (ha : 0<a) (hb : 0<b) :
    RulerDoubleCodec (ConsumedPackedB b) (ConsumedPackedA a) a :=
  packedRulerDouble (UnitRulerB b) a (consumedInnerPositive b hb) ha

theorem consumedPackedABFactors {a b : Nat} (ha : 0<a) (hb : 0<b)
    (x y : Fin (ConsumedPackedB b))
    (same : (consumedPackedAB a b ha hb).keptB x=(consumedPackedAB a b ha hb).keptB y) :
    consumedPackedKeepB hb x=consumedPackedKeepB hb y ∧
    consumedPackedCount hb x=consumedPackedCount hb y := by
  change consumedPackedInner hb x=consumedPackedInner hb y at same
  exact ⟨congrArg (unitRulerOld hb) same,
    congrArg (fun v : Fin (UnitRulerB b) => rulerLowBit (unitRulerBits v)) same⟩

end TwoTapes.Physical.Preparation
