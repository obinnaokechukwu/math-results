module
public import WindowTexFixedActualOriginalExpandedAfter146MeasuredMaterial
public import WindowTexFixedActualOriginalRefinedFin146BeforeCorrectedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Before the first paid original 145 placement trigger, the
actual selected expanded placement/deposit/rewind body is the
literal old Fin146 run with the same tapes, heads and clock. The
statement does not require that the future placement gate is hit. -/
theorem texFixedActualExpandedBeforePlacementMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (seed : Configuration 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (n cut : Nat) (before : ∀ t<cut,(run old seed t).state≠145) :
    let T := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret old n
    ∀ t≤cut,run T (texFixedActualOriginalExpandedSeedMaterial n seed) t=
      texFixedActualOriginalExpandedSeedMaterial n (run old seed t) := by
  intro T
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let psize := 18+4*(n+1)
  let bank := texFixedActualExpandedPlacementBankMaterial (b:=b) (p:=p) ha hA hr n
  let Q := texFixedActualExpandedPlacementTableMaterial ha hA hr n old
  let stop := phaseSpliceNewMode 146 (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
  let dep := texFixedSecondLiftBank P
    (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
  let J := phaseSpliceTable Q dep stop (0 : Fin 2)
  let rewind := signedRulerDriveTable (b:=TexFixedSecondFullB p b)
    (fun w => rulerLowBit (unitRulerBits (P.readA w))) .left .stay false
  let originQ := phaseSpliceOldCfg psize seed
  let originJ := phaseSpliceOldCfg 2 originQ
  let origin := phaseSpliceOldCfg 2 originJ
  have keepQ (t : Nat) (ht : t≤cut) :
      run Q originQ t=phaseSpliceOldCfg psize (run old seed t) := by
    exact texActualWidthNoFirePhysicalPrefixMaterial old bank (fun q=>q=145)
      ⟨0,by omega⟩ seed cut before t ht
  have lowQ (t : Nat) (ht : t≤cut) : (run Q originQ t).state.val<146 := by
    rw [keepQ t ht]
    exact (run old seed t).state.isLt
  have noStop (t : Nat) (ht : t<cut) : (run Q originQ t).state≠stop := by
    intro bad
    have eq := congrArg Fin.val bad
    change (run Q originQ t).state.val=146+(⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize).val at eq
    have lt := lowQ t ht.le
    omega
  have keepJ (t : Nat) (ht : t≤cut) :
      run J originJ t=phaseSpliceOldCfg 2 (run Q originQ t) :=
    texActualWidthNoFirePhysicalPrefixMaterial Q dep (fun q=>q=stop) (0 : Fin 2)
      originQ cut noStop t ht
  have noRewind (t : Nat) (ht : t<cut) :
      (run J originJ t).state≠phaseSpliceNewMode (146+psize) (1 : Fin 2) := by
    intro bad
    have eq := congrArg Fin.val bad
    rw [keepJ t ht.le] at eq
    change (run Q originQ t).state.val=146+psize+1 at eq
    have lt := lowQ t ht.le
    omega
  have keepT (t : Nat) (ht : t≤cut) :
      run T origin t=phaseSpliceOldCfg 2 (run J originJ t) :=
    texActualWidthNoFirePhysicalPrefixMaterial J rewind
      (fun q=>q=phaseSpliceNewMode (146+psize) (1 : Fin 2)) (0 : Fin 2)
      originJ cut noRewind t ht
  intro t ht
  change run T origin t=_
  rw [keepT t ht,keepJ t ht,keepQ t ht]
  rfl

end TwoTapes.Physical.Preparation
