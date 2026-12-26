module
public import WindowTexActualMovingReinstallHeaderBranchMaterial
public import WindowTexOriginalWindowCopybackActualLaneFields

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The true positive and zero local header rows preserve the
original record body and caller digit, even at the first
record cell for a unit child. Only actual header reauthor and
external lane-guide clear are permitted. -/
theorem texOriginalActualMovingHeaderRowsKeep {a p b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (q : Fin 3) (x : Fin a) (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let T:=texActualMovingReinstallHeaderBranchTableMaterial (a:=a) hd hr D hg
    let _H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    let y:=(T q x w).writeB
    (texChildHeaderPackedWriter hd).preserved (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) y))=
      (texChildHeaderPackedWriter hd).preserved (unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) w)) ∧
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) y)=unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    texEpochRecordLeftRead hg y=texEpochRecordLeftRead hg w := by
  intro T H y
  by_cases active : q=0
  · have f:=texOriginalActualMovingReinstallHeaderLetter hd hr D hg w
    have word : y=texEpochLaneGuidePutAll D hg (if H.token w then H.put w (H.first w) (H.last w) else w) (fun _=>false) := by
      unfold y T texActualMovingReinstallHeaderBranchTableMaterial
      rw [ite_eq_left active]
      by_cases tok : H.token w=true <;> simp [H,tok]
    rw [word]
    exact ⟨f.2.1,f.2.2.1,f.2.2.2.1⟩
  · have same : y=w := by unfold y T texActualMovingReinstallHeaderBranchTableMaterial; simp [active]
    rw [same]
    exact ⟨rfl,rfl,rfl⟩

theorem texOriginalActualMovingHeaderEveryPrefixKeepsBody {a p b k r g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let T:=texActualMovingReinstallHeaderBranchTableMaterial (a:=a) hd hr D hg
    let R:=run T c
    ∀ t z,
      (∀ j,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)) j=
        texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
      unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z))=
        unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) := by
  intro T R t
  induction t with
  | zero => intro z; exact ⟨fun _=>rfl,rfl,rfl⟩
  | succ t ih =>
    intro z
    let x:=R t
    let row:=T x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have f:=texOriginalActualMovingHeaderRowsKeep hd hr D hg x.state (x.tapeA x.headA) (x.tapeB x.headB)
    by_cases atCell:z=x.headB
    · subst z
      change (∀ j,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (overwrite x.tapeB x.headB row.writeB x.headB)) j=_) ∧
        unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (overwrite x.tapeB x.headB row.writeB x.headB))=unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB x.headB)) ∧
        texEpochRecordLeftRead hg (overwrite x.tapeB x.headB row.writeB x.headB)=texEpochRecordLeftRead hg (c.tapeB x.headB)
      rw [overwrite,ite_eq_left rfl]
      have old:=ih x.headB
      refine ⟨?_,f.2.1.trans old.2.1,f.2.2.trans old.2.2⟩
      intro j
      have same:=congrArg (fun raw=>E (stationaryTaggedSlotData hp raw) j) f.1
      exact same.trans (old.1 j)
    · change (∀ j,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (overwrite x.tapeB x.headB row.writeB z)) j=_) ∧
        unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (overwrite x.tapeB x.headB row.writeB z))=unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
        texEpochRecordLeftRead hg (overwrite x.tapeB x.headB row.writeB z)=texEpochRecordLeftRead hg (c.tapeB z)
      rw [overwrite,ite_eq_right atCell]
      exact ih z

end TwoTapes.Physical.Preparation
