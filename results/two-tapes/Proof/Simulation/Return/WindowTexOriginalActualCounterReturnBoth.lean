module
public import WindowTexOriginalActualMovingLastDecisionFromWall
public import WindowTexOriginalActualShiftReturnsToRetainedCue
public import WindowTexActualEpochLaneGuideLens
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowTexOriginalActualFitStickySplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Concrete complete physical guide/raw observation is injective:
the record-left digit and finite lane code are the two true
nested stationarySlot digits, not another alphabet. -/
theorem texOriginalActualGuideWordExt {r b k : Nat} (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (x y : Fin (TexEpochRecordGuideSize r*b))
    (left : texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y)
    (lanes : ∀ j,texEpochLaneGuideRead D hg x j=texEpochLaneGuideRead D hg y j)
    (raw : stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y) :
    x=y := by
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
  rw [←reconstruct (texEpochRecordGuidePos hg) x,
      ←reconstruct (texEpochRecordGuidePos hg) y,payload,raw]

/-- Uniform two copies of the real selected cue return. The
actual last bit stays in finite control only across this
local read-only/marker-clear bank, never across recursion. -/
def texOriginalActualCounterReturnMode (last : Bool) (q : Fin 4) : Fin 8 :=
  ⟨(if last then 4 else 0)+q.val,by cases last <;> simp <;> omega⟩

def texOriginalActualCounterReturnBoth {a b : Nat} (ret : Table 4 a b) : Table 8 a b :=
  fun q x y=>
    let last:=decide (4≤q.val)
    let row:=ret ⟨q.val%4,Nat.mod_lt _ (by decide)⟩ x y
    ⟨texOriginalActualCounterReturnMode last row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩

theorem texOriginalActualCounterReturnBothReplay {a b : Nat} (ret : Table 4 a b)
    (last : Bool) (c : Configuration 4 a b) (paid : Nat) :
    let embed:=fun x : Configuration 4 a b=>(⟨texOriginalActualCounterReturnMode last x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩:Configuration 8 a b)
    ∀ t≤paid,run (texOriginalActualCounterReturnBoth ret) (embed c) t=embed (run ret c t) := by
  intro embed t ht
  induction t with
  | zero=>rfl
  | succ t ih =>
    have prior:=ih (by omega)
    change step (texOriginalActualCounterReturnBoth ret) (run (texOriginalActualCounterReturnBoth ret) (embed c) t)=_
    rw [prior]
    let v:=run ret c t
    have bit:decide (4≤(texOriginalActualCounterReturnMode last v.state).val)=last:=by
      unfold texOriginalActualCounterReturnMode
      have b:=v.state.isLt
      cases last <;> simp
    have index:(⟨(texOriginalActualCounterReturnMode last v.state).val%4,Nat.mod_lt _ (by decide)⟩:Fin 4)=v.state:=by
      apply Fin.ext
      unfold texOriginalActualCounterReturnMode
      have b:=v.state.isLt
      cases last <;> simp
    unfold step
    dsimp only [embed,texOriginalActualCounterReturnBoth]
    rw [bit,index]
    rfl

end TwoTapes.Physical.Preparation
