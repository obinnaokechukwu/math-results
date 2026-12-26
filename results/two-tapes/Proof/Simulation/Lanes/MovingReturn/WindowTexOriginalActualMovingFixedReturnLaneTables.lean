module
public import WindowTexOriginalActualOrientedReturnBranchMeasured
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowUnarySignedRulerSweepPair
public import WindowTexOriginalActualSignReserveInlet
public import WindowTexOriginalActualSignAuthorRead
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalMovingReturnModeCount (j : Nat) : Nat := 8+(j+2)+3+10+10

def texOriginalMovingReturnPositiveStop (j : Nat) : Fin (texOriginalMovingReturnModeCount j) :=
  phaseSpliceOldMode 10 (phaseSpliceNewMode (8+(j+2)+3) (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))))
def texOriginalMovingReturnNegativeStop (j : Nat) : Fin (texOriginalMovingReturnModeCount j) :=
  phaseSpliceNewMode (8+(j+2)+3+10) (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2)))

theorem texOriginalMovingReturnStopsDistinct (j : Nat) :
    texOriginalMovingReturnPositiveStop j≠texOriginalMovingReturnNegativeStop j := by
  intro eq; have v:=congrArg Fin.val eq
  dsimp [texOriginalMovingReturnPositiveStop,texOriginalMovingReturnNegativeStop,phaseSpliceOldMode,phaseSpliceNewMode] at v
  omega

def texOriginalActualMovingReturnLaneTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    : Table (texOriginalMovingReturnModeCount lane.val) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .right .stay true false
  let inlet := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
    (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
  let read := phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
    (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
  let posId := phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)
  let negId := phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3)
  let posTable := texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane false slotLow
  let negTable := texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane true slotLow
  phaseSpliceTable (phaseSpliceTable read posTable posId (0:Fin 10))
    negTable (phaseSpliceOldMode 10 negId) (0:Fin 10)

def texOriginalMovingReturnUniformCount (k : Nat) : Nat := k+35

theorem texOriginalMovingReturnFits {k : Nat} (j : Fin k) :
    texOriginalMovingReturnModeCount j.val+2≤texOriginalMovingReturnUniformCount k := by
  have lim:=j.isLt
  unfold texOriginalMovingReturnModeCount texOriginalMovingReturnUniformCount
  omega

def texOriginalActualMovingReturnPaddedLane {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    : Table (texOriginalMovingReturnUniformCount k) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  texOriginalPadTwoTable (texOriginalMovingReturnFits lane)
    (texOriginalMovingReturnPositiveStop lane.val) (texOriginalMovingReturnNegativeStop lane.val)
    (texOriginalActualMovingReturnLaneTable hp hd hh hr hg D E lane low high slotLow)

def texOriginalActualAllMovingReturnTable {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low high slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    : Table (texOriginalMovingReturnUniformCount k*(k-1+1)) (TexActualSuccessShiftA p a)
      (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let q := texOriginalMovingReturnUniformCount k
  let posStop : Fin q := ⟨q-2,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  let negStop : Fin q := ⟨q-1,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  let launch : Fin q := ⟨0,by unfold q texOriginalMovingReturnUniformCount; omega⟩
  texActualFixedLanePrefixTableMaterial (fun lane : Fin k=>texOriginalActualMovingReturnPaddedLane hp hd hh hr hg D E lane low high slotLow)
    posStop negStop launch (k-1) (by omega)

end TwoTapes.Physical.Preparation
