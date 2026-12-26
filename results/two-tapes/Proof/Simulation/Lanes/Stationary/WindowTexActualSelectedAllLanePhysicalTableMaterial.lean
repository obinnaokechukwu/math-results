module
public import WindowTexActualSelectedAllLanePhysicalComponentsMaterial
public import WindowTexActualSelectedAllLaneDistinctHighFactoryMaterial
public import WindowTexActualFirstMovingLaunch10Material
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The distinct current physical fixed all-lane table. Each actual
finite lane is selected from the exact genuine local physical
constructors. The early changed high author is separate from the
read-only final back8; the fresh final10 uses the real stationary
high, first short and navigation readers. No runtime scale or
ghost clock occurs in this table; no historical identity claimed. -/
def texActualSelectedAllLanePhysicalTableMaterial {p a b k g r : Nat}
    (hk : 0<k) (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g) :
    Table (texActualR6OneLaneCountMaterial k*(k-1+1)+10) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E
  let comps:=fun (lane : Fin k) negative=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler negative
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let lanePrefix:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun j=>comps j false) (fun j=>comps j true) back
  let highD:=fun w=>texEpochLaneGuideRead G hg w (Fin.last k)
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let nav:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let last:=texActualFirstMovingLaunch10TableMaterial highD lo hi nav
  texActualEitherTerminalSpliceMaterial lanePrefix last
    (phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) (texActualR6LaneForwardStopMaterial k))
    (phaseSpliceNewMode (texActualR6OneLaneCountMaterial k*(k-1)) (texActualR6LaneNegativeStopMaterial k)) (0:Fin 10)

end TwoTapes.Physical.Preparation
