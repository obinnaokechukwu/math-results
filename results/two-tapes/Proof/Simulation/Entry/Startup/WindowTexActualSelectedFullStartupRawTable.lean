module
public import WindowTexActualSelectedOriginalQ0ThroughAllocatorWithPhysicalPrefixesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact selected allocator on the actual raw current startup carrier.
All program parameters are fixed once; no exponent, cut or clock
enters the table. -/
def texActualSelectedAllocatorCyclicBank {a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (K : Nat) :
    Table (texFrameSlotsModeCount K) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
  let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
  let putFirst:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
  let putLater:=texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
  let lo:=fun w=>rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))
  let hi:=fun w=>rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) (F.oldWord w)))
  texFrameSlotsCyclicTable K F putFirst putLater lo hi

def texActualSelectedFullStartupRawModeCount (k K : Nat) : Nat :=
  146+(18+4*(k+1))+2+2+1+8+8+texFrameSlotsModeCount K

def texActualSelectedFullStartupRawStop (k K : Nat) : Fin (texActualSelectedFullStartupRawModeCount k K) :=
  phaseSpliceNewMode (146+(18+4*(k+1))+2+2+1+8+8) (texFrameSlotsPaidStop K)

/-- The fixed literal table whose measured execution is the native
selected original q0-through-allocator proof. This is not the old
unrecovered historical V-width formula. -/
def texActualSelectedFullStartupRawTable {a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (base : Table 116 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) (k K : Nat) :
    Table (texActualSelectedFullStartupRawModeCount k K) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
  let N:=146+(18+4*(k+1))+2+2+1+8
  let T:=texActualSelectedExpandedArithmeticTable hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
  let ATable:=texActualSelectedAllocatorCyclicBank ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K
  phaseSpliceTable T ATable (phaseSpliceNewMode N (7:Fin 8)) (texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6))

def texActualSelectedFullStartupRawSeed {a b r p : Nat} (k K : Nat)
    (seed : Configuration 116 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) :
    Configuration (texActualSelectedFullStartupRawModeCount k K) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
  phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8
    (texWidthRepeatableOldView (p:=8) (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed seed))))

theorem texActualSelectedFullStartupRawSeedFields {a b r p : Nat} (k K : Nat)
    (seed : Configuration 116 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b)) :
    let x:=texActualSelectedFullStartupRawSeed k K seed
    x.state.val=seed.state.val ∧ x.headA=seed.headA ∧ x.headB=seed.headB ∧
      x.tapeA=seed.tapeA ∧ x.tapeB=seed.tapeB := by
  intro x
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
