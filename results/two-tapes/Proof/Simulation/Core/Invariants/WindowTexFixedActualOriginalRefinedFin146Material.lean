module
public import WindowTexFixedActualOriginalSecondDispatcherMaterial
public import WindowUnaryLiteralSecondRulerGateExclusion
public import WindowUnaryShortStageOnA
public import WindowUnaryShortTwoRewind
public import WindowPhysicalPhasePredicateSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original Fin166 continuation using the independently named
actual literal second dispatcher and the same original physical
predicate-copy/reset/header mounts. No local placement size.
No new alphabet, no historical definition equality or installed
global P claim. -/
def texFixedActualOriginalRefinedFin146 {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) :
    Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let shortLoB := fun w=>rulerLowBit (unitRulerBits (P.readB w))
  let lastB := fun w : Fin (TexFixedSecondFullB p b)=>
    (texChildHeaderPackedWriter hbody).last (unitRulerOld hret w)
  let dispatch := texFixedActualOriginalSecondDispatcher ha0 hb0 ha hb hA hr hp hB hbody hret base
  let copy := texFixedSecondLiftBank P
    (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
  let T140 := phaseSpliceWhenTable dispatch copy literalSecondCopyGate (0 : Fin 2)
  let T144 := phaseSpliceTable T140 (unaryShortTwoRewindTable shortLoA shortLoB)
    (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
  let T146 := phaseSpliceTable T144 (unaryBHeaderExitTable (a:=TexFixedSecondFullA r a) lastB)
    (phaseSpliceNewMode 140 (3 : Fin 4)) (0 : Fin 2)
  T146

def texFixedActualOriginalRefinedFin146Seed {a b : Nat} (c : Configuration 116 a b) :
    Configuration 146 a b :=
  phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (literalSecondOldCfg c)))

theorem texFixedActualOriginalRefinedFin146SeedPhysical {a b : Nat} (c : Configuration 116 a b) :
    let seed := texFixedActualOriginalRefinedFin146Seed c
    seed.state.val=c.state.val ∧ seed.tapeA=c.tapeA ∧ seed.tapeB=c.tapeB ∧
      seed.headA=c.headA ∧ seed.headB=c.headB := ⟨rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
