module
public import WindowTexActualLateMovingFullHeaderWriterMaterial
public import WindowTexActualEpochLaneGuideLens
public import WindowTexOriginalSharedFrameCarrierMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual earlier sibling's physical protected exponent is
the local donor for the next sibling of exactly the same scale.
Reinstall its real token/first/last on the same cells while
advancing to the true record start, and clear reused outer
alignment guides on those actual scanned cells. A zero call
reads the real nonpositive header and does one stay tick.
There is no distant parent-header scan per moving sibling. -/
def texOriginalActualMovingReinstallHeaderTable {a p b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) :
    Table 2 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let H := texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
  fun q x y=>if q=0 then
    if H.token y then
      ⟨if H.last y then 1 else 0,x,texEpochLaneGuidePutAll D hg (H.put y (H.first y) (H.last y)) (fun _=>false),.stay,.right⟩
    else ⟨1,x,texEpochLaneGuidePutAll D hg y (fun _=>false),.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualMovingReinstallHeaderLetter {p b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    let u:=if H.token w then H.put w (H.first w) (H.last w) else w
    let y:=texEpochLaneGuidePutAll D hg u (fun _=>false)
    (H.token y,H.first y,H.last y)=(H.token w,H.first w,H.last w) ∧
    (texChildHeaderPackedWriter hd).preserved (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) y))=
      (texChildHeaderPackedWriter hd).preserved (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)) ∧
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) y)=unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    texEpochRecordLeftRead hg y=texEpochRecordLeftRead hg w ∧
    (∀ j,texEpochLaneGuideRead D hg y j=false) := by
  intro H u y
  have fields := texEpochLaneGuidePutAllFields D hg u (fun _=>false)
  have oldEq : stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) u := fields.2.2.1
  have letters : (H.token y,H.first y,H.last y)=(H.token u,H.first u,H.last u) := by
    rw [texActualLateMovingFullHeaderLetterMaterial,texActualLateMovingFullHeaderLetterMaterial,oldEq]
  refine ⟨letters.trans ?_,?_,?_,fields.2.1.trans ?_,fields.1⟩
  · by_cases token : H.token w=true
    · dsimp [u]; rw [ite_eq_left token]
      obtain ⟨t,f,l,_⟩ := H.exact w (H.first w) (H.last w)
      rw [t,f,l,token]
    · dsimp [u]; rw [ite_eq_right token]
  · rw [oldEq]
    by_cases token : H.token w=true
    · dsimp [u]; rw [ite_eq_left token]
      exact (texActualLateMovingFullHeaderPutFieldsMaterial hd hr (texEpochRecordGuidePos hg) w (H.first w) (H.last w)).2.2.2.2.2
    · dsimp [u]; rw [ite_eq_right token]
  · rw [oldEq]
    by_cases token : H.token w=true
    · dsimp [u]; rw [ite_eq_left token]
      exact (texActualLateMovingFullHeaderPutFieldsMaterial hd hr (texEpochRecordGuidePos hg) w (H.first w) (H.last w)).2.2.2.1
    · dsimp [u]; rw [ite_eq_right token]
  · by_cases token : H.token w=true
    · dsimp [u]; rw [ite_eq_left token]
      have keep := (texActualLateMovingFullHeaderPutFieldsMaterial hd hr (texEpochRecordGuidePos hg) w (H.first w) (H.last w)).2.2.2.2.1
      exact congrArg (fun z=>decide (stationarySlotPayload (by decide : 0<2) z=(1:Fin 2))) keep
    · dsimp [u]; rw [ite_eq_right token]

end TwoTapes.Physical.Preparation
