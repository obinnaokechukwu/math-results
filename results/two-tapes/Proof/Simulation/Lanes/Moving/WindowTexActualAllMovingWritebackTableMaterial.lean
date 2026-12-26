module
public import WindowTexActualMovingWritebackLaneBranchTableMaterial
public import WindowTexActualMovingSignReadFromWHighMaterial
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualMovingWritebackLaneCount (j : Nat) : Nat := 8+(j+2)+3+51+51
def texOriginalActualMovingWritebackLanePositiveStop (j : Nat) : Fin (texOriginalActualMovingWritebackLaneCount j) :=
  phaseSpliceOldMode 51 (phaseSpliceNewMode (8+(j+2)+3) (50:Fin 51))
def texOriginalActualMovingWritebackLaneNegativeStop (j : Nat) : Fin (texOriginalActualMovingWritebackLaneCount j) :=
  phaseSpliceNewMode (8+(j+2)+3+51) (50:Fin 51)

theorem texActualMovingWritebackStopsDistinctMaterial (j : Nat) :
    texOriginalActualMovingWritebackLanePositiveStop j≠texOriginalActualMovingWritebackLaneNegativeStop j := by
  intro eq
  have v:=congrArg Fin.val eq
  dsimp [texOriginalActualMovingWritebackLanePositiveStop,texOriginalActualMovingWritebackLaneNegativeStop,
    phaseSpliceOldMode,phaseSpliceNewMode] at v
  omega

def texOriginalActualMovingWritebackLaneTable {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) :
    Table (texOriginalActualMovingWritebackLaneCount lane.val) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let pair:=signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lo hi .right .stay true false
  let inlet:=phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
  let read:=phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
    (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
  let pos:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane false
  let neg:=texActualMovingWritebackLaneBranchTableMaterial h0 hN hw ha hA hp hd hh hr hg D E lane true
  phaseSpliceTable (phaseSpliceTable read pos (phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)) (0:Fin 51))
    neg (phaseSpliceOldMode 51 (phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3))) (0:Fin 51)

def texOriginalActualMovingWritebackUniformCount (k : Nat) : Nat := k+116

theorem texOriginalActualMovingWritebackLaneFits {k : Nat} (j : Fin k) :
    texOriginalActualMovingWritebackLaneCount j.val+2≤texOriginalActualMovingWritebackUniformCount k := by
  have b:=j.isLt
  unfold texOriginalActualMovingWritebackLaneCount texOriginalActualMovingWritebackUniformCount
  omega

def texOriginalActualMovingWritebackPaddedLane {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) :
    Table (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  texOriginalPadTwoTable (texOriginalActualMovingWritebackLaneFits lane)
    (texOriginalActualMovingWritebackLanePositiveStop lane.val) (texOriginalActualMovingWritebackLaneNegativeStop lane.val)
    (texOriginalActualMovingWritebackLaneTable h0 hN hw ha hA hp hd hh hr hg D E lane)

def texOriginalActualAllMovingWritebackCount (k : Nat) : Nat := texOriginalActualMovingWritebackUniformCount k*(k-1+1)
def texOriginalActualAllMovingWritebackPositiveStop (k : Nat) : Fin (texOriginalActualAllMovingWritebackCount k) :=
  phaseSpliceNewMode (texOriginalActualMovingWritebackUniformCount k*(k-1)) ⟨texOriginalActualMovingWritebackUniformCount k-2,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩
def texOriginalActualAllMovingWritebackNegativeStop (k : Nat) : Fin (texOriginalActualAllMovingWritebackCount k) :=
  phaseSpliceNewMode (texOriginalActualMovingWritebackUniformCount k*(k-1)) ⟨texOriginalActualMovingWritebackUniformCount k-1,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩

def texOriginalActualAllMovingWritebackTable {p a b k g r : Nat} (hk : 0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) :
    Table (texOriginalActualAllMovingWritebackCount k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let q:=texOriginalActualMovingWritebackUniformCount k
  texActualFixedLanePrefixTableMaterial (fun lane : Fin k=>texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E lane)
    ⟨q-2,by unfold q texOriginalActualMovingWritebackUniformCount; omega⟩
    ⟨q-1,by unfold q texOriginalActualMovingWritebackUniformCount; omega⟩
    ⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩ (k-1) (by omega)

end TwoTapes.Physical.Preparation
