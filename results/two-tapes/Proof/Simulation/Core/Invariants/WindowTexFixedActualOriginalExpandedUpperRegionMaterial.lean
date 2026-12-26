module
public import WindowTexFixedActualOriginalExpandedAfter146MeasuredMaterial
public import WindowTexFixedActualOriginalRefinedFin146Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texExpandedWidthUpperThroughPredicate {q p a b : Nat}
    (old : Table q a b) (next : Table p a b) (fires : Fin q → Prop) [DecidablePred fires] (launch : Fin p)
    (lower : Nat) (cap : lower≤q)
    (closed : ∀ k x y,lower≤(k : Fin q).val → lower≤(old k x y).state.val) :
    ∀ k x y, lower≤(k : Fin (q+p)).val →
      lower≤(phaseSpliceWhenTable old next fires launch k x y).state.val := by
  intro k x y inside
  unfold phaseSpliceWhenTable
  split
  · rename_i low
    dsimp only
    split
    · change lower≤q+_
      omega
    · exact closed ⟨k.val,low⟩ x y inside
  · change lower≤q+_
    omega

private theorem texExpandedWidthUpperThroughGraft {q p a b : Nat}
    (old : Table q a b) (next : Table p a b) (gate : Fin q) (launch : Fin p)
    (lower : Nat) (cap : lower≤q)
    (closed : ∀ k x y,lower≤(k : Fin q).val → lower≤(old k x y).state.val) :
    ∀ k x y, lower≤(k : Fin (q+p)).val →
      lower≤(phaseSpliceTable old next gate launch k x y).state.val :=
  texExpandedWidthUpperThroughPredicate old next (fun k => k=gate) launch lower cap closed

/-- The newly named concrete 146 body, not the historical old
outer-wrapper, has no return to corrected gate 114 after the actual
old upper region starts. This follows from the literal dispatcher
and each actual splice's mode range. -/
theorem texFixedActualOriginalRefined146UpperRegion {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) :
    let T := texFixedActualOriginalRefinedFin146 ha0 hb0 ha hb hA hr hp hB hbody hret base
    ∀ q x y, 116≤(q : Fin 146).val → 116≤(T q x y).state.val := by
  intro T
  unfold T texFixedActualOriginalRefinedFin146
  refine texExpandedWidthUpperThroughGraft (q:=144) (p:=2) _ _ _ _ 116 (by decide) ?_
  refine texExpandedWidthUpperThroughGraft (q:=140) (p:=4) _ _ _ _ 116 (by decide) ?_
  refine texExpandedWidthUpperThroughPredicate (q:=138) (p:=2) _ _ _ _ 116 (by decide) ?_
  intro q x y above
  have no114 : q≠114 := by
    intro h
    rw [h] at above
    exact (by decide : ¬(116≤114)) above
  have no115 : q≠115 := by
    intro h
    rw [h] at above
    exact (by decide : ¬(116≤115)) above
  unfold texFixedActualOriginalSecondDispatcher texOriginalSecondDispatcherWordRefinement
  dsimp only
  rw [ite_eq_right no114,ite_eq_right no115,dite_eq_right (Nat.not_lt.mpr above)]
  by_cases singleton : q=116
  · rw [ite_eq_left singleton]
    exact above
  · rw [ite_eq_right singleton]
    change 116≤117+_
    omega

/-- The expanded fixed local placement only adds disjoint genuine
physical banks above the original upper region. Once old mode 117
has been reached, neither corrected row 114 nor 115 can be seen. -/
theorem texFixedActualOriginalExpandedUpperRegionMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) (n : Nat) :
    let old := texFixedActualOriginalRefinedFin146 ha0 hb0 ha hb hA hr hp hB hbody hret base
    let T := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret old n
    ∀ q x y, 116≤(q : Fin (146+(18+4*(n+1))+2+2)).val → 116≤(T q x y).state.val := by
  intro old T
  unfold T texFixedActualOriginalExpandedAfter146MeasuredMaterial texFixedActualExpandedPlacementTableMaterial
  refine texExpandedWidthUpperThroughGraft (q:=146+(18+4*(n+1))+2) (p:=2) _ _ _ _ 116 (by omega) ?_
  refine texExpandedWidthUpperThroughGraft (q:=146+(18+4*(n+1))) (p:=2) _ _ _ _ 116 (by omega) ?_
  refine texExpandedWidthUpperThroughGraft (q:=146) (p:=18+4*(n+1)) _ _ _ _ 116 (by decide) ?_
  exact texFixedActualOriginalRefined146UpperRegion ha0 hb0 ha hb hA hr hp hB hbody hret base

end TwoTapes.Physical.Preparation
