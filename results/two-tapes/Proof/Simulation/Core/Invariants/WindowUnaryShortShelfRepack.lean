module

public import WindowUnaryShortShelfCore

public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The old word and endpoint digit completely determine a physical
packed B symbol, not just two independently correct observations. -/
theorem unaryShortBaseRepack {b : Nat} (word : 0<b) (x : Fin (UnitRulerB b)) :
    unitRulerPack word (unitRulerOld word x) (unitRulerBits x)=x := by
  have fits : x.val<b*4 := x.isLt
  have digit : x.val/b<4 := by
    apply (Nat.div_lt_iff_lt_mul word).2
    simpa only [Nat.mul_comm] using fits
  have exactValue : x.val%b+b*(x.val/b)=x.val := Nat.mod_add_div x.val b
  apply Fin.ext
  change (x.val%b+b*((x.val/b)%4))%(b*4)=x.val
  rw [Nat.mod_eq_of_lt digit,exactValue,Nat.mod_eq_of_lt fits]

/-- Repack both short digits and the entire old B word. -/
theorem unaryShortShelfRepack {b : Nat} (word : 0<b) (x : Fin (UnaryShortShelfB b)) :
    unaryShortShelfPack word (unaryShortShelfOld word x)
      (unitRulerBits (unaryShortShelfInner word x)) (unitRulerBits x)=x := by
  let inner := unaryShortShelfInner word x
  have putInner : unitRulerPack word (unitRulerOld word inner) (unitRulerBits inner)=inner :=
    unaryShortBaseRepack word inner
  change unitRulerPack (unaryShortShelfInnerPositive b word)
    (unitRulerPack word (unitRulerOld word inner) (unitRulerBits inner)) (unitRulerBits x)=x
  rw [putInner]
  exact unaryShortBaseRepack (unaryShortShelfInnerPositive b word) x

theorem unaryShortShelfRawEq {b : Nat} (word : 0<b) (x y : Fin (UnaryShortShelfB b))
    (raw : unaryShortShelfOld word x=unaryShortShelfOld word y)
    (work : unitRulerBits (unaryShortShelfInner word x)=unitRulerBits (unaryShortShelfInner word y))
    (ends : unitRulerBits x=unitRulerBits y) : x=y := by
  calc
    x = unaryShortShelfPack word (unaryShortShelfOld word x)
          (unitRulerBits (unaryShortShelfInner word x)) (unitRulerBits x) := (unaryShortShelfRepack word x).symm
    _ = unaryShortShelfPack word (unaryShortShelfOld word y)
          (unitRulerBits (unaryShortShelfInner word y)) (unitRulerBits y) := by rw [raw,work,ends]
    _ = y := unaryShortShelfRepack word y

end TwoTapes.Physical.Preparation
