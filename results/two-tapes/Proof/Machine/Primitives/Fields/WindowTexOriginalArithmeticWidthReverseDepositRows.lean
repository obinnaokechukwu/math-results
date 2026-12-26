module
public import WindowTexSmallFourSlotDedicatedArithmeticAuthor

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Copy the two physically measured fresh A delimiters to the distinct
local B arithmetic layer, with an actual zero digit on each paid row.
The lower original B word is opaque and never modified. No numeric
width resides in the controller, and no exterior stop bit is read. -/
def texOriginalArithmeticWidthReverseDepositTable {a b : Nat} (hb : 0<b) :
    Table 2 (UnitRulerB a) (ConsumedPackedB b) :=
  fun q x y =>
    if q=0 then
      let lo := rulerLowBit (unitRulerBits x)
      let hi := rulerHighBit (unitRulerBits x)
      let motion := if lo then Motion.stay else .left
      ⟨if lo then 1 else 0,x,texSmallFourSlotAuthorWord hb y lo hi,motion,motion⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalArithmeticWidthReverseDepositRow {a b : Nat} (hb : 0<b)
    (x : Fin (UnitRulerB a)) (y : Fin (ConsumedPackedB b)) :
    let lo := rulerLowBit (unitRulerBits x)
    let hi := rulerHighBit (unitRulerBits x)
    let motion := if lo then Motion.stay else .left
    let F := texDedicatedSlotCounterLens hb
    let row := texOriginalArithmeticWidthReverseDepositTable hb 0 x y
    row=⟨if lo then 1 else 0,x,texSmallFourSlotAuthorWord hb y lo hi,motion,motion⟩ ∧
    F.oldWord row.writeB=F.oldWord y ∧
    F.digit row.writeB=false ∧ F.lo row.writeB=lo ∧ F.hi row.writeB=hi := by
  intro lo hi motion F row
  exact ⟨rfl,texSmallFourSlotAuthorWordFields hb y lo hi⟩

end TwoTapes.Physical.Preparation
