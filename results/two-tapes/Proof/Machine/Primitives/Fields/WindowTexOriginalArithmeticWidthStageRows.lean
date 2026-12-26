module
public import WindowUnaryLiteralMeasuredShortTrim
public import WindowUnaryRulerPackedCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The two-bit A staging lane is separate from the old physical A word.
Nothing about the numerical width is stored in the control. -/
def texOriginalWidthStagePut {a : Nat} (ha : 0<a) (x : Fin (UnitRulerB a))
    (lo hi : Bool) : Fin (UnitRulerB a) :=
  unitRulerPack ha (unitRulerOld ha x)
    (if hi then (if lo then 3 else 2) else (if lo then 1 else 0))

theorem texOriginalWidthStagePutFields {a : Nat} (ha : 0<a) (x : Fin (UnitRulerB a))
    (lo hi : Bool) :
    let w := texOriginalWidthStagePut ha x lo hi
    unitRulerOld ha w=unitRulerOld ha x ∧
      rulerLowBit (unitRulerBits w)=lo ∧ rulerHighBit (unitRulerBits w)=hi := by
  intro w
  let tag : Fin 4 := if hi then (if lo then 3 else 2) else (if lo then 1 else 0)
  have pack : w=unitRulerPack ha (unitRulerOld ha x) tag := rfl
  rw [pack]
  obtain ⟨raw,bits⟩ := unitRulerPackFields ha (unitRulerOld ha x) tag
  have canonical : tag=rulerTwoBits lo hi := by
    change (if hi then (if lo then 3 else 2) else (if lo then 1 else 0) : Fin 4)=
      rulerTwoBits lo hi
    cases lo <;> cases hi <;> decide
  refine ⟨raw,?_,?_⟩
  · rw [bits,canonical]
    exact (rulerTwoBitsRead lo hi).1
  · rw [bits,canonical]
    exact (rulerTwoBitsRead lo hi).2

/-- Find the genuine current short right endpoint without reading an
unmarked exterior. Then lay one A guide cell per remaining original
unary header column up to its genuine right endpoint. Both endpoints
are written explicitly on the new lane, including the singleton case. -/
def texOriginalWidthStageTable {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := tag) U) : Table 4 (UnitRulerB a) b :=
  fun q x y =>
    if q=0 then ⟨if S.last y then 1 else 0,x,y,.stay,.right⟩
    else if q=1 ∨ q=2 then
      let hi := U.last (U.keepB y)
      let lo := decide (q=1)
      ⟨if hi then 3 else 2,texOriginalWidthStagePut ha x lo hi,y,
        if hi then .stay else .right,if hi then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalWidthStageSeekRow {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := tag) U) (x : Fin (UnitRulerB a)) (y : Fin b) :
    texOriginalWidthStageTable ha S 0 x y =
      ⟨if S.last y then 1 else 0,x,y,.stay,.right⟩ := rfl

theorem texOriginalWidthStageCopyRow {a b pa pb tag : Nat}
    (ha : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := tag) U) (q : Fin 4) (active : q=1 ∨ q=2)
    (x : Fin (UnitRulerB a)) (y : Fin b) :
    let hi := U.last (U.keepB y)
    let lo := decide (q=1)
    texOriginalWidthStageTable ha S q x y =
      ⟨if hi then 3 else 2,texOriginalWidthStagePut ha x lo hi,y,
        if hi then .stay else .right,if hi then .stay else .right⟩ := by
  intro hi lo
  have nz : q≠0 := by
    rcases active with h | h
    · rw [h]; decide
    · rw [h]; decide
  unfold texOriginalWidthStageTable
  rw [ite_eq_right nz,ite_eq_left active]

end TwoTapes.Physical.Preparation
