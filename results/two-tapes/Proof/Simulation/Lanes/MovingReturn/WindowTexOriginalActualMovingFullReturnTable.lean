module
public import WindowTexOriginalActualMovingReturnReadbackTable
public import WindowTexOriginalActualMovingReturnInitialReanchor
public import WindowTexOriginalActualMovingFixedReturnLaneTables
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualMovingReturnInitialReanchorTable {a b k r : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (slotLow : Fin a → Bool) :
    Table 6 a (TexEpochRecordGuideSize r*b) :=
  let mark:=fun w=>texEpochLaneGuideRead D hg w lane.castSucc
  let wHigh:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
  let seek:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) mark
  let home:=phaseSpliceTable (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) slotLow .left .stay false)
    (texOriginalActualRetainedEdgeRewindTable (a:=a) wHigh true) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable seek home (1:Fin 2) (0:Fin 4)

def texOriginalActualMovingFullReturnCount (K k : Nat) : Nat :=
  (texOriginalActualMovingReturnReadbackCount K+6)+texOriginalMovingReturnUniformCount k*(k-1+1)

def texOriginalActualMovingFullReturnPositiveStop (K k : Nat) :
    Fin (texOriginalActualMovingFullReturnCount K k) :=
  phaseSpliceNewMode (texOriginalActualMovingReturnReadbackCount K+6)
    (phaseSpliceNewMode (texOriginalMovingReturnUniformCount k*(k-1))
      (⟨texOriginalMovingReturnUniformCount k-2,by unfold texOriginalMovingReturnUniformCount; omega⟩ :
        Fin (texOriginalMovingReturnUniformCount k)))

def texOriginalActualMovingFullReturnNegativeStop (K k : Nat) :
    Fin (texOriginalActualMovingFullReturnCount K k) :=
  phaseSpliceNewMode (texOriginalActualMovingReturnReadbackCount K+6)
    (phaseSpliceNewMode (texOriginalMovingReturnUniformCount k*(k-1))
      (⟨texOriginalMovingReturnUniformCount k-1,by unfold texOriginalMovingReturnUniformCount; omega⟩ :
        Fin (texOriginalMovingReturnUniformCount k)))

/-- The literal complete code2 physical return controller.
Actual full slot repaint/cap/header/readback, true six-mode
reanchor through a still-authored selected cue, then all fixed
selected signed return lanes. No runtime table growth, no
assumed old return-head pose and no hidden global sign flag. -/
def texOriginalActualMovingFullReturnTable {K p a b k g r : Nat} (hk : 0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool) :
    Table (texOriginalActualMovingFullReturnCount K k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let old:=texOriginalActualMovingReturnReadbackTable (K:=K) h0 hN hw ha hA hp hd hh hr hg D loB hiB
  let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let high:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let reanchor:=texOriginalActualMovingReturnInitialReanchorTable D hg ⟨0,hk⟩ slotLow
  let first:=phaseSpliceTable old reanchor (phaseSpliceNewMode ((3+(K+11)+3)+16) (phaseSpliceNewMode 3 (1:Fin 2))) (0:Fin 6)
  let all:=texOriginalActualAllMovingReturnTable hk hp hd hh hr hg D E low high slotLow
  phaseSpliceTable first all (phaseSpliceNewMode (texOriginalActualMovingReturnReadbackCount K) (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))))
    ⟨0,by unfold texOriginalMovingReturnUniformCount; exact Nat.mul_pos (by omega) (by omega)⟩

end TwoTapes.Physical.Preparation
