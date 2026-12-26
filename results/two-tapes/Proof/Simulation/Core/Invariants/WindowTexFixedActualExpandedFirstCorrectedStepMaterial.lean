module
public import WindowTexFixedActualExpandedBeforePlacementMaterial
public import WindowTexOriginalSecondDispatcherWordRefinementRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The outgoing original corrected row truly enters the upper
region. This is a single physical tick on the selected expanded
old controller; no width bank or future trace is a hypothesis. -/
theorem texFixedActualExpandedFirstCorrectedStepMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (k e : Nat) (ready : seed.state=(if e=0 then 115 else 114)) :
    let F := texFixedActualOriginalRefinedFin146 ha0 hb0 ha hb hA hr hp hB hbody hret base
    let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial ha0 hb0 ha hb hA hr hp hB hbody hret F k
    let origin := texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed seed)
    116≤(step old origin).state.val := by
  intro F old origin
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
  let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
  let D := texFixedActualOriginalSecondDispatcher ha0 hb0 ha hb hA hr hp hB hbody hret base
  let v := literalSecondOldCfg seed
  let copy := texFixedSecondLiftBank P
    (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
  let T140 := phaseSpliceWhenTable D copy literalSecondCopyGate (0 : Fin 2)
  let reset := unaryShortTwoRewindTable
    (fun w=>rulerLowBit (unitRulerBits (P.readA w)))
    (fun w=>rulerLowBit (unitRulerBits (P.readB w)))
  let T144 := phaseSpliceTable T140 reset (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
  let exit := unaryBHeaderExitTable (a:=TexFixedSecondFullA r a)
    (fun w=>(texChildHeaderPackedWriter hbody).last (unitRulerOld hret w))
  let c := phaseSpliceOldCfg 2 v
  let f := phaseSpliceOldCfg 4 c
  let h := phaseSpliceOldCfg 2 f
  have seedLow : seed.state.val<116 := seed.state.isLt
  have dLow : (run D v 0).state.val<116 := seedLow
  have noC (t : Nat) (ht : t<1) : ¬literalSecondCopyGate (run D v t).state := by
    have zero : t=0 := by omega
    subst t
    intro hit
    rcases hit with h | h
    · have eq : (run D v 0).state.val=116 := congrArg Fin.val h
      omega
    · have eq : (run D v 0).state.val=126 := congrArg Fin.val h
      omega
  have keepC :
      run T140 c 1=phaseSpliceOldCfg 2 (run D v 1) :=
    texActualWidthNoFirePhysicalPrefixMaterial D copy literalSecondCopyGate (0 : Fin 2) v 1 noC 1 (by decide)
  have noReset (t : Nat) (ht : t<1) :
      (run T140 c t).state≠phaseSpliceNewMode 138 (1 : Fin 2) := by
    have zero : t=0 := by omega
    subst t
    intro bad
    have eq : seed.state.val=139 := congrArg Fin.val bad
    exact (by omega : seed.state.val≠139) eq
  have keepR :
      run T144 f 1=phaseSpliceOldCfg 4 (run T140 c 1) :=
    texActualWidthNoFirePhysicalPrefixMaterial T140 reset (fun q=>q=phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
      c 1 noReset 1 (by decide)
  have noExit (t : Nat) (ht : t<1) :
      (run T144 f t).state≠phaseSpliceNewMode 140 (3 : Fin 4) := by
    have zero : t=0 := by omega
    subst t
    intro bad
    have eq : seed.state.val=143 := congrArg Fin.val bad
    exact (by omega : seed.state.val≠143) eq
  have keepF :
      run F h 1=phaseSpliceOldCfg 2 (run T144 f 1) :=
    texActualWidthNoFirePhysicalPrefixMaterial T144 exit (fun q=>q=phaseSpliceNewMode 140 (3 : Fin 4)) (0 : Fin 2)
      f 1 noExit 1 (by decide)
  have noPlace (t : Nat) (ht : t<1) : (run F h t).state≠145 := by
    have zero : t=0 := by omega
    subst t
    intro bad
    have eq : seed.state.val=145 := congrArg Fin.val bad
    exact (by omega : seed.state.val≠145) eq
  have keepOld :
      run old origin 1=texFixedActualOriginalExpandedSeedMaterial k (run F h 1) :=
    texFixedActualExpandedBeforePlacementMaterial ha0 hb0 ha hb hA hr hp hB hbody hret F h k 1 noPlace 1 (by decide)
  have oldD : 116≤(run D v 1).state.val := by
    have earlier : ∀t<0,(run base seed t).state≠114 ∧ (run base seed t).state≠115 :=
      fun t ht=>(Nat.not_lt_zero t ht).elim
    by_cases z : e=0
    · have atZero : (run base seed 0).state=115 := ready.trans (ite_eq_left z)
      have final := texOriginalSecondDispatcherWordRefinementZeroRunMaterial U.singleB base M seed 0 earlier atZero
      have state : (run D v 1).state.val=116 := congrArg (fun x : Configuration 138 _ _=>x.state.val) final
      omega
    · have atPos : (run base seed 0).state=114 := ready.trans (ite_eq_right z)
      have final := texOriginalSecondDispatcherWordRefinementPositiveRunMaterial U.singleB base M seed 0 earlier atPos 0
      have state : (run D v 1).state.val=117 := congrArg (fun x : Configuration 138 _ _=>x.state.val) final
      omega
  change 116≤(run old origin 1).state.val
  rw [keepOld,keepF,keepR,keepC]
  exact oldD

end TwoTapes.Physical.Preparation
