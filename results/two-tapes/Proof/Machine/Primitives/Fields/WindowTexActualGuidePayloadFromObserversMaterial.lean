module
public import WindowTexOriginalActualCounterReturnBoth
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualGuidePayloadFromObserversMaterial {r b k : Nat} (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (x y : Fin (TexEpochRecordGuideSize r*b))
    (left : texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y)
    (lanes : ∀ j,texEpochLaneGuideRead D hg x j=texEpochLaneGuideRead D hg y j) :
    stationarySlotPayload (texEpochRecordGuidePos hg) x=stationarySlotPayload (texEpochRecordGuidePos hg) y := by
  let l:=fun w : Fin (TexEpochRecordGuideSize r*b)=>stationarySlotPayload (by decide : 0<2) (stationarySlotPayload (texEpochRecordGuidePos hg) w)
  have lEq:l x=l y:=by
    change decide (l x=(1:Fin 2))=decide (l y=(1:Fin 2)) at left
    apply Fin.ext
    have hx: (l x).val<2:=(l x).isLt
    have hy: (l y).val<2:=(l y).isLt
    by_cases one:l x=1
    · have h : l y=1 := decide_eq_true_eq.mp (left.symm.trans (decide_eq_true_eq.mpr one))
      rw [one,h]
    · have no:l y≠1:=by
        intro oneY
        exact one (decide_eq_true_eq.mp (left.trans (decide_eq_true_eq.mpr oneY)))
      have xv:(l x).val≠1:=fun h=>one (Fin.ext h)
      have yv:(l y).val≠1:=fun h=>no (Fin.ext h)
      omega
  have gEq:texEpochRecordGuideRead hg x=texEpochRecordGuideRead hg y:=D.symm.injective (funext lanes)
  have reconstruct {p h : Nat} (hp : 0<p) (w : Fin (p*h)) :
      stationarySlotWord (stationarySlotPayload hp w) (stationarySlotOld hp w)=w :=
    (texEpochActualSlotSplit hp).symm_apply_apply w
  have payload : stationarySlotPayload (texEpochRecordGuidePos hg) x=stationarySlotPayload (texEpochRecordGuidePos hg) y:=by
    rw [←reconstruct (by decide : 0<2) (stationarySlotPayload (texEpochRecordGuidePos hg) x),
        ←reconstruct (by decide : 0<2) (stationarySlotPayload (texEpochRecordGuidePos hg) y)]
    change stationarySlotWord (l x) (texEpochRecordGuideRead hg x)=stationarySlotWord (l y) (texEpochRecordGuideRead hg y)
    rw [lEq,gEq]
  exact payload

end TwoTapes.Physical.Preparation
