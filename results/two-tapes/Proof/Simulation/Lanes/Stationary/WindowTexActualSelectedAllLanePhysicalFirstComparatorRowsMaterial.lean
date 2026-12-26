module
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualFixedLanePrefixFirstOtherRowMaterial
public import WindowTexActualDistinctHighSignedLaneComparatorOtherRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every ordinary row of the exact selected comparator order13
in the actual complete fixed all-lane bank is the same literal
selected comparator row, with the zero-based mode value.
The three real comparator terminals are left to actual branch
rows of that complete bank. No old program identity. -/
theorem texActualSelectedAllLanePhysicalFirstComparatorRowsMaterial {p a b k g r : Nat}
    (hk : 0<k) (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (filler : Fin g)
    (i : Fin 13) (other8 : i≠8) (other10 : i≠10) (other12 : i≠12)
    (x : Fin (TexActualSuccessShiftA p a)) (y : Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)) :
    let n:=texActualR6OneLaneCountMaterial k*(k-1+1)+10
    let embed:=fun j : Fin 13=> (⟨j.val,by
      have width:=texActualSelectedDistinctHighAllLanePrefixWidthMaterial k hk
      have room:=texActualFirstOrderAllLaneRoomMaterial k hk
      have jCap:=j.isLt
      dsimp [n]
      omega⟩ : Fin n)
    let order:=texActualSelectedFirstOrderTableMaterial hk G hg hp ha hA hd hh hr E
    let row:=order i x y
    texActualSelectedAllLanePhysicalTableMaterial hk h0 hN hw ha hA hp hb hB hd hh hr G hg E filler (embed i) x y=
      ⟨embed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=by
  intro n embed order row
  let s:=texActualR6LaneSuffixCountMaterial k
  let laneWidth:=texActualR6OneLaneCountMaterial k
  let forward:=fun (j : Fin k)=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E j filler false
  let backward:=fun (j : Fin k)=>texActualSelectedAllLaneComponentsMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E j filler true
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let allOrder:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E
  let banks:=fun j=>texActualSelectedDistinctHighSignedLaneTableMaterial (allOrder j) (forward j) (backward j) back
  let lane : Fin k:=⟨0,hk⟩
  let localMode:=fun j : Fin 13=>phaseSpliceOldMode s (phaseSpliceOldMode s j)
  let g0:=texActualR6LaneForwardStopMaterial k
  let g1:=texActualR6LaneNegativeStopMaterial k
  let entry:=texActualR6LaneEntryMaterial k
  let N:=k-1
  have Nfit : N<k:=by dsimp [N]; omega
  let priorBank:=texActualFixedLanePrefixTableMaterial banks g0 g1 entry N Nfit
  let preMode (j : Fin laneWidth) : Fin (laneWidth*(N+1)):=⟨j.val,j.isLt.trans_le (by
    have h:=Nat.mul_le_mul_left laneWidth (show 1≤N+1 by omega)
    simpa only [Nat.mul_one] using h)⟩
  have widthEq : laneWidth=315+2*k:=(texActualR6SignedLaneWidthsMaterial k).2
  have suffixEq : s=151+k:=(texActualR6SignedLaneWidthsMaterial k).1
  have v0 : g0.val=13+s-1:=rfl
  have v1 : g1.val=laneWidth-1:=rfl
  have no0 : localMode i≠g0:=by
    intro eq
    have val:=congrArg Fin.val eq
    change i.val=g0.val at val
    rw [v0,suffixEq] at val
    have bound:=i.isLt
    omega
  have no1 : localMode i≠g1:=by
    intro eq
    have val:=congrArg Fin.val eq
    change i.val=g1.val at val
    rw [v1,widthEq] at val
    have bound:=i.isLt
    omega
  have localRow : banks lane (localMode i) x y=⟨localMode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=
    texActualDistinctHighSignedLaneComparatorOtherRowsMaterial (allOrder lane) (forward lane) (backward lane) back i other8 other10 other12 x y
  have prefixRow:=texActualFixedLanePrefixFirstOtherRowMaterial banks g0 g1 entry hk N Nfit (localMode i) x y no0 no1
  change priorBank (preMode (localMode i)) x y=⟨preMode (banks lane (localMode i) x y).state,
    (banks lane (localMode i) x y).writeA,(banks lane (localMode i) x y).writeB,
    (banks lane (localMode i) x y).moveA,(banks lane (localMode i) x y).moveB⟩ at prefixRow
  rw [localRow] at prefixRow
  let final:=texActualFirstMovingLaunch10TableMaterial (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexFixedArithFullB p b) (fun w=>texEpochLaneGuideRead G hg w (Fin.last k))
    (fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w))
    (fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w))
    (fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w)))
  have noGate0 : preMode (localMode i)≠phaseSpliceNewMode (laneWidth*N) g0:=by
    intro eq
    have val:=congrArg Fin.val eq
    change i.val=laneWidth*N+g0.val at val
    rw [v0,suffixEq] at val
    have b:=i.isLt
    omega
  have noGate1 : preMode (localMode i)≠phaseSpliceNewMode (laneWidth*N) g1:=by
    intro eq
    have val:=congrArg Fin.val eq
    change i.val=laneWidth*N+g1.val at val
    rw [v1,widthEq] at val
    have b:=i.isLt
    omega
  have finalRow:=texActualEitherTerminalOldOtherRowMaterial priorBank final (phaseSpliceNewMode (laneWidth*N) g0)
    (phaseSpliceNewMode (laneWidth*N) g1) (0:Fin 10) (preMode (localMode i)) x y noGate0 noGate1
  change texActualEitherTerminalSpliceMaterial priorBank final (phaseSpliceNewMode (laneWidth*N) g0)
    (phaseSpliceNewMode (laneWidth*N) g1) (0:Fin 10) (phaseSpliceOldMode 10 (preMode (localMode i))) x y=_
  rw [prefixRow] at finalRow
  exact finalRow

end TwoTapes.Physical.Preparation
