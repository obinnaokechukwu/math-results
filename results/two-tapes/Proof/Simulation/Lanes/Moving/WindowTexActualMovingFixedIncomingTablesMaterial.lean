module
public import WindowTexActualMovingIncomingLaneMaterial
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualMovingIncomingSignWidthMaterial (j : Nat) : Nat := (((j+2)+8)+2+12+4)
def texActualMovingIncomingModeCountMaterial (j : Nat) : Nat :=
  4+(8+(j+2)+3+texActualMovingIncomingSignWidthMaterial j+texActualMovingIncomingSignWidthMaterial j)

def texActualMovingIncomingPositiveStopMaterial (j : Nat) : Fin (texActualMovingIncomingModeCountMaterial j) :=
  phaseSpliceNewMode 4 (phaseSpliceOldMode (texActualMovingIncomingSignWidthMaterial j)
    (phaseSpliceNewMode (8+(j+2)+3) (phaseSpliceNewMode ((((j+2)+8)+2)+12) (phaseSpliceNewMode 2 (1:Fin 2)))))
def texActualMovingIncomingNegativeStopMaterial (j : Nat) : Fin (texActualMovingIncomingModeCountMaterial j) :=
  phaseSpliceNewMode 4 (phaseSpliceNewMode (8+(j+2)+3+texActualMovingIncomingSignWidthMaterial j)
    (phaseSpliceNewMode ((((j+2)+8)+2)+12) (phaseSpliceNewMode 2 (1:Fin 2))))
theorem texActualMovingIncomingStopsDistinctMaterial (j : Nat) :
    texActualMovingIncomingPositiveStopMaterial j≠texActualMovingIncomingNegativeStopMaterial j := by
  intro eq; have v:=congrArg Fin.val eq
  dsimp [texActualMovingIncomingPositiveStopMaterial,texActualMovingIncomingNegativeStopMaterial,
    texActualMovingIncomingSignWidthMaterial,phaseSpliceOldMode,phaseSpliceNewMode] at v
  omega

def texActualMovingIncomingLaneTableMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    : Table (texActualMovingIncomingModeCountMaterial lane.val) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .right .stay true false
  let inlet := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
  let read := phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
    (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
  let posId := phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)
  let negId := phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3)
  let width := (((lane.val+2)+8)+2+12+4)
  let posTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane false low high slotLow
  let negTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane true low high slotLow
  let next := phaseSpliceTable (phaseSpliceTable read posTable posId (0:Fin width))
    negTable (phaseSpliceOldMode width negId) (0:Fin width)
  let clear := phaseSpliceTable (texEpochClearSelectedStationaryGuideTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane)
    (texActualMovingWHighRightRows (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)))
    (1:Fin 2) (0:Fin 2)
  phaseSpliceTable clear next (phaseSpliceNewMode 2 (1:Fin 2)) 0

def texActualMovingIncomingUniformCountMaterial (k : Nat) : Nat := 3*k+75
theorem texActualMovingIncomingFitsMaterial {k : Nat} (j : Fin k) :
    texActualMovingIncomingModeCountMaterial j.val+2≤texActualMovingIncomingUniformCountMaterial k := by
  have lim:=j.isLt
  unfold texActualMovingIncomingModeCountMaterial texActualMovingIncomingSignWidthMaterial texActualMovingIncomingUniformCountMaterial
  omega

def texActualMovingIncomingPaddedLaneMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    : Table (texActualMovingIncomingUniformCountMaterial k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  texOriginalPadTwoTable (texActualMovingIncomingFitsMaterial lane)
    (texActualMovingIncomingPositiveStopMaterial lane.val) (texActualMovingIncomingNegativeStopMaterial lane.val)
    (texActualMovingIncomingLaneTableMaterial hp hd hh hr hg D E lane low high slotLow)

def texActualAllMovingIncomingTableMaterial {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    : Table (texActualMovingIncomingUniformCountMaterial k*(k-1+1)) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let q := texActualMovingIncomingUniformCountMaterial k
  let posStop : Fin q := ⟨q-2,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
  let negStop : Fin q := ⟨q-1,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
  let launch : Fin q := ⟨0,by unfold q texActualMovingIncomingUniformCountMaterial; omega⟩
  texActualFixedLanePrefixTableMaterial (fun lane : Fin k=>texActualMovingIncomingPaddedLaneMaterial hp hd hh hr hg D E lane low high slotLow)
    posStop negStop launch (k-1) (by omega)

end TwoTapes.Physical.Preparation
