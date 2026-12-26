module
public import WindowTexActualR6MovingRangeSubMaterial
public import WindowTexActualInitialMovingReadyTableMaterial
public import WindowTexActualR6ConcreteMovingPostBanksMaterial
public import WindowTexActualMovingFixedIncomingTablesMaterial
public import WindowTexOriginalActualAllMovingSaverTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal actual range9 ready/decision/saver tables, distinct from
range16 signed incoming and range10 returned child. -/
structure TexActualR6MovingPreparationBanksMaterial (k a b : Nat) where
  ready : Table 28 a b
  decision : Table 20 a b
  saver : Table (texOriginalActualAllMovingSaverCount k) a b

def texActualR6ConcreteMovingPreparationBanksMaterial {p a b k g r : Nat}
    (hk:0<k) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin g) :
    TexActualR6MovingPreparationBanksMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let lane:Fin k:=⟨0,hk⟩
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
  let guide:=fun w=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
  let loB:=fun w=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let hiB:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  ⟨texActualInitialMovingReadyTableMaterial hN hw ha hA hp loB hiB guide D hg lane,
    texOriginalActualMovingLastDecisionTable F D hg lane guide,
    texOriginalActualAllMovingSaverTable hk hp hd hh hr hg D E lo hi filler⟩

def texActualR6MovingFirstReadyModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 9 ⟨0,by change 0<(28+20)+14*(W.lanes-1+1); omega⟩

def texActualR6MovingSaverModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 9 ⟨48,by
    change 48<(28+20)+14*(W.lanes-1+1)
    have p:0<W.lanes-1+1:=by omega
    omega⟩

def texActualR6MovingIncomingModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 16 ⟨0,by
    change 0<(3*W.lanes+75)*(W.lanes-1+1)
    exact Nat.mul_pos (by omega) (by omega)⟩

def texActualR6MovingChildEntryModeMaterial (q:Nat) (W:TexActualR6CoreWidthsMaterial) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 17 ⟨0,by change 0<26; decide⟩

def texActualR6MovingIncomingPositiveStopMaterial (k:Nat) : Fin (texActualMovingIncomingUniformCountMaterial k*(k-1+1)) :=
  phaseSpliceNewMode (texActualMovingIncomingUniformCountMaterial k*(k-1))
    (⟨texActualMovingIncomingUniformCountMaterial k-2,by unfold texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin (texActualMovingIncomingUniformCountMaterial k))

def texActualR6MovingIncomingNegativeStopMaterial (k:Nat) : Fin (texActualMovingIncomingUniformCountMaterial k*(k-1+1)) :=
  phaseSpliceNewMode (texActualMovingIncomingUniformCountMaterial k*(k-1))
    (⟨texActualMovingIncomingUniformCountMaterial k-1,by unfold texActualMovingIncomingUniformCountMaterial; omega⟩ : Fin (texActualMovingIncomingUniformCountMaterial k))

/-- Literal authenticated original preparation / signed incoming
descriptor. Ready27 goes to decision28. Actual ordinary decision15
goes to saver48; last19 bypasses it to incoming range16. Saver and
both signed incoming exits are their original producing rows.
No arbitrary caller mode or inferred successor. -/
structure TexActualR6MovingPrefixDescriptorMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) (a b : Nat) where
  range : Fin 23
  n : Nat
  off : Nat
  room : off+n≤texActualR6CoreRangeWidthMaterial W range.val
  bank : Table n a b
  exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W))

def texActualR6MovingPrefixDescriptorMaterial {q a b : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (id:Fin 4) : TexActualR6MovingPrefixDescriptorMaterial q W a b :=
  match id.val with
  | 0=>⟨9,28,0,by change 0+28≤(28+20)+14*(W.lanes-1+1); omega,C.ready,
      fun i=>if i=texActualInitialMovingReadyStopMaterial then some (texActualR6MovingCurrentDecisionModeMaterial q W) else none⟩
  | 1=>⟨9,20,28,by change 28+20≤(28+20)+14*(W.lanes-1+1); omega,C.decision,
      fun i=>if i=texOriginalActualMovingOrdinaryStop then some (texActualR6MovingSaverModeMaterial q W)
        else if i=texOriginalActualMovingLastStop then some (texActualR6MovingIncomingModeMaterial q W) else none⟩
  | 2=>⟨9,texOriginalActualAllMovingSaverCount W.lanes,48,by
      change 48+14*(W.lanes-1+1)≤(28+20)+14*(W.lanes-1+1)
      omega,C.saver,
      fun i=>if i=texOriginalActualAllMovingSaverStop W.lanes then some (texActualR6MovingIncomingModeMaterial q W) else none⟩
  | _=>⟨16,texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1),0,by change 0+(3*W.lanes+75)*(W.lanes-1+1)≤(3*W.lanes+75)*(W.lanes-1+1); omega,incoming,
      fun i=>if i=texActualR6MovingIncomingPositiveStopMaterial W.lanes∨i=texActualR6MovingIncomingNegativeStopMaterial W.lanes
        then some (texActualR6MovingChildEntryModeMaterial q W) else none⟩

def texActualR6MovingPrefixDescriptorSuffixMaterial {q a b : Nat} (W:TexActualR6CoreWidthsMaterial)
    (B:TexActualR6MovingPrefixDescriptorMaterial q W a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  texActualR6MovingRangeSubSuffixMaterial W B.range B.off B.room B.bank B.exit rest

/-- Literal fixed ranges 9 and 16 installed once; entry17's
separate physical bank is intentionally not claimed here. -/
def texActualR6MovingPrefixSuffixMaterial {q a b : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (C:TexActualR6MovingPreparationBanksMaterial W.lanes a b)
    (incoming:Table (texActualMovingIncomingUniformCountMaterial W.lanes*(W.lanes-1+1)) a b)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :=
  let B:=texActualR6MovingPrefixDescriptorMaterial (q:=q) W C incoming
  texActualR6MovingPrefixDescriptorSuffixMaterial W (B 0)
    (texActualR6MovingPrefixDescriptorSuffixMaterial W (B 1)
      (texActualR6MovingPrefixDescriptorSuffixMaterial W (B 2)
        (texActualR6MovingPrefixDescriptorSuffixMaterial W (B 3) rest)))

end TwoTapes.Physical.Preparation
