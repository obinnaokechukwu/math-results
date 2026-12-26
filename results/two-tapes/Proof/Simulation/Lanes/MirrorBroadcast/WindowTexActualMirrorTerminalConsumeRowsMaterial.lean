module
public import WindowTexActualEpochMirrorHighDeposit
public import WindowTexOriginalRetainedRightGuideMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Consume both flags that the actual temporary mirror author
placed in this scratch word. At the known genuine temporary
marker, neither is a persistent stationary-left/ordinary high
guide. Every logical lane and the complete original packed word
are retained. This is not a clearing of the actual data/head mark. -/
def texEpochTemporaryMirrorConsumeMaterial {b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) : Fin (TexEpochRecordGuideSize r*b) :=
  texEpochRecordLeftPut hg (texEpochLaneGuidePut D hg w (Fin.last k) false) false

theorem texEpochTemporaryMirrorConsumeFieldsMaterial {b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) :
    let y:=texEpochTemporaryMirrorConsumeMaterial D hg w
    texEpochRecordLeftRead hg y=false ∧
    texEpochLaneGuideRead D hg y (Fin.last k)=false ∧
    (∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg y j=texEpochLaneGuideRead D hg w j) ∧
    stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) w ∧
    texEpochMirrorHighMarker D hg y=false := by
  intro y
  let mid:=texEpochLaneGuidePut D hg w (Fin.last k) false
  have lane:=texEpochLaneGuidePutFields D hg w (Fin.last k) false
  have edge:=texEpochRecordLeftPutFields hg mid false
  have edgeGuide : texEpochRecordGuideRead hg y=texEpochRecordGuideRead hg mid := edge.2.1
  have edgeLeft : texEpochRecordLeftRead hg y=false := edge.1
  have same (j : Fin (k+1)) : texEpochLaneGuideRead D hg y j=texEpochLaneGuideRead D hg mid j := by
    unfold texEpochLaneGuideRead
    rw [edgeGuide]
  refine ⟨edge.1,(same (Fin.last k)).trans lane.1,?_,edge.2.2.trans lane.2.2.2,?_⟩
  · intro j other
    exact (same j).trans (lane.2.1 j other)
  · unfold texEpochMirrorHighMarker
    rw [edgeLeft]
    rfl

/-- Distinct candidate initial mirror-seek bank. The genuine
already-paid terminal row first reads the actual temporary
selector, then consumes its two authored flags and stays.
All continuing and parked rows are the existing read-only
physical seek rows. No new state, movement or tick is added. -/
def texActualMirrorTerminalConsumeSeekMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>
    if q=0 then
      if texEpochMirrorHighMarker D hg y then
        ⟨1,x,texEpochTemporaryMirrorConsumeMaterial D hg y,.stay,.stay⟩
      else ⟨0,x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualMirrorTerminalConsumeSeekRowMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (q : Fin 2) (x : Fin a) (y : Fin (TexEpochRecordGuideSize r*b)) :
    let old:=texOriginalRetainedSeekParentRight (a:=a) (texEpochMirrorHighMarker D hg) q x y
    let actual:=texActualMirrorTerminalConsumeSeekMaterial D hg q x y
    actual.state=old.state ∧ actual.writeA=old.writeA ∧
    actual.moveA=old.moveA ∧ actual.moveB=old.moveB ∧
    stationarySlotOld (texEpochRecordGuidePos hg) actual.writeB=
      stationarySlotOld (texEpochRecordGuidePos hg) old.writeB ∧
    (∀ j,j≠Fin.last k →
      texEpochLaneGuideRead D hg actual.writeB j=texEpochLaneGuideRead D hg old.writeB j) ∧
    (q≠0 ∨ texEpochMirrorHighMarker D hg y=false → actual=old) := by
  intro old actual
  by_cases live : q=0
  · by_cases hit : texEpochMirrorHighMarker D hg y=true
    · have o : old=⟨1,x,y,.stay,.stay⟩ := by
        unfold old texOriginalRetainedSeekParentRight
        simp [live,hit]
      have aRow : actual=⟨1,x,texEpochTemporaryMirrorConsumeMaterial D hg y,.stay,.stay⟩ := by
        unfold actual texActualMirrorTerminalConsumeSeekMaterial
        simp [live,hit]
      rw [o,aRow]
      have f:=texEpochTemporaryMirrorConsumeFieldsMaterial D hg y
      refine ⟨rfl,rfl,rfl,rfl,f.2.2.2.1,f.2.2.1,?_⟩
      intro impossible
      rcases impossible with h|h
      · exact False.elim (h live)
      · exact False.elim ((by decide : (true:Bool)≠false) (hit.symm.trans h))
    · have no : texEpochMirrorHighMarker D hg y=false := Bool.eq_false_of_not_eq_true hit
      have same : actual=old := by
        unfold actual old texActualMirrorTerminalConsumeSeekMaterial texOriginalRetainedSeekParentRight
        simp [live,no]
      rw [same]
      exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _=>rfl,fun _=>rfl⟩
  · have same : actual=old := by
      unfold actual old texActualMirrorTerminalConsumeSeekMaterial texOriginalRetainedSeekParentRight
      rw [ite_eq_right live,ite_eq_right live]
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _=>rfl,fun _=>rfl⟩

end TwoTapes.Physical.Preparation
