module
public import WindowTexFixedActualOriginalExpandedUpperRegionMaterial
public import WindowTexFixedActualPreparedWidthRoundTripMaterial
public import WindowTexPreparedInnerShortCopyFields
public import WindowTexOriginalRepeatablePostWidthRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed actual expanded old table plus one real returning width bank.
Its finite mode count is fixed at compile time by k. -/
def texFixedActualOriginalExpandedWidthTableMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b)) (k : Nat) :
    Table (146+(18+4*(k+1))+2+2+1+8) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b) :=
  let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let T146 := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret T146 k
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  texOriginalRepeatableWidthInterpose old bank ⟨114,by omega⟩
    (phaseSpliceOldMode 4 (0 : Fin 4)) (phaseSpliceNewMode 4 (3 : Fin 4))

/-- Exact entire physical post-width trace after the true old upper
region has been entered. The original expanded placement is retained
without further width trigger. -/
theorem texFixedActualOriginalExpandedPostWidthRunMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b)) (k : Nat)
    (seed : Configuration (146+(18+4*(k+1))+2+2) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (entered : 116≤seed.state.val) (t : Nat) :
    let T146 := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
    let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret T146 k
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    run T (texWidthRepeatableOldView (p:=8) seed) t=
      texWidthRepeatableOldView (p:=8) (run old seed t) := by
  intro T146 old T
  let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  exact texOriginalRepeatablePostWidthRun old bank ⟨114,by omega⟩
    (phaseSpliceOldMode 4 (0 : Fin 4)) (phaseSpliceNewMode 4 (3 : Fin 4)) 116 (by change 114<116; decide)
    (texFixedActualOriginalExpandedUpperRegionMaterial hw hb0 ha hb hA hr hp hB hbody hret base k) seed entered t

end TwoTapes.Physical.Preparation
