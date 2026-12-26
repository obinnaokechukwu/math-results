module
public import WindowTexFixedActualExpandedBeforePlacementMaterial
public import WindowTexOriginalRepeatableInterposeBeforeFirstGateMaterial
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact same selected expanded width host until the actual first
corrected mode of the literal Fin116 base run. No width, copy,
placement, deposit or rewind instruction can fire early. -/
theorem texFixedActualExpandedWidthBeforeCorrectedMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (k : Nat) (seed : Configuration 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (first : Nat) (earlier : ∀ t<first,(run base seed t).state≠114 ∧ (run base seed t).state≠115) :
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let mount := fun c => texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed c))
    ∀ t≤first,run T (mount seed) t=mount (run base seed t) := by
  intro T mount
  let q := 146+(18+4*(k+1))+2+2
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  let gate : Fin q := ⟨114,by dsimp [q]; omega⟩
  let launch : Fin 8 := phaseSpliceOldMode 4 (0 : Fin 4)
  let done : Fin 8 := phaseSpliceNewMode 4 (3 : Fin 4)
  let seedF := texFixedActualOriginalRefinedFin146Seed seed
  let origin := texFixedActualOriginalExpandedSeedMaterial k seedF
  have sameF (t : Nat) (ht : t≤first) :
      run F seedF t=texFixedActualOriginalRefinedFin146Seed (run base seed t) :=
    texFixedActualOriginalRefinedFin146BeforeCorrected hw hb0 ha hb hA hr hp hB hbody hret base seed first earlier t ht
  have noPlace (t : Nat) (ht : t<first) : (run F seedF t).state≠145 := by
    intro bad
    have val : (run F seedF t).state.val=145 := congrArg Fin.val bad
    rw [sameF t ht.le] at val
    change (run base seed t).state.val=145 at val
    have bound := (run base seed t).state.isLt
    omega
  have sameOld (t : Nat) (ht : t≤first) :
      run old origin t=texFixedActualOriginalExpandedSeedMaterial k
        (texFixedActualOriginalRefinedFin146Seed (run base seed t)) := by
    rw [texFixedActualExpandedBeforePlacementMaterial hw hb0 ha hb hA hr hp hB hbody hret
      F seedF k first noPlace t ht,sameF t ht]
  have noWidth (t : Nat) (ht : t<first) : (run old origin t).state≠gate := by
    intro bad
    have val : (run old origin t).state.val=114 := congrArg Fin.val bad
    rw [sameOld t ht.le] at val
    exact (earlier t ht).1 (Fin.ext val)
  intro t ht
  have sameWidth :
      run T (mount seed) t=texWidthRepeatableOldView (p:=8) (run old origin t) :=
    texOriginalRepeatableInterposeBeforeFirstGate old bank gate launch done origin first noWidth t ht
  rw [sameWidth,sameOld t ht]

end TwoTapes.Physical.Preparation
