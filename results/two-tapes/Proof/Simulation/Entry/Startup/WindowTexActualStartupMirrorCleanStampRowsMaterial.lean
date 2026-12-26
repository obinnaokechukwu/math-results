module
public import WindowTexActualSelectedStartupMirrorStampMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Reset only a stale temporary mirror conjunction. The original
record-left, all logical lane guides, and complete raw B word stay
unchanged. A genuine ordinary high guide with record-left false is
not erased. No additional physical tick or head motion is used. -/
def texEpochTemporaryMirrorEraseMaterial {b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) : Fin (TexEpochRecordGuideSize r*b) :=
  if texEpochMirrorHighMarker D hg w then texEpochLaneGuidePut D hg w (Fin.last k) false else w

theorem texEpochTemporaryMirrorEraseFieldsMaterial {b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) :
    let y:=texEpochTemporaryMirrorEraseMaterial D hg w
    texEpochMirrorHighMarker D hg y=false ∧
    texEpochRecordLeftRead hg y=texEpochRecordLeftRead hg w ∧
    (∀ j,j≠Fin.last k → texEpochLaneGuideRead D hg y j=texEpochLaneGuideRead D hg w j) ∧
    stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) w := by
  intro y
  by_cases stale : texEpochMirrorHighMarker D hg w=true
  · have eq : y=texEpochLaneGuidePut D hg w (Fin.last k) false := by
      unfold y texEpochTemporaryMirrorEraseMaterial
      rw [ite_eq_left stale]
    rw [eq]
    have fields:=texEpochLaneGuidePutFields D hg w (Fin.last k) false
    refine ⟨?_,fields.2.2.1,fields.2.1,fields.2.2.2⟩
    unfold texEpochMirrorHighMarker
    rw [fields.1]
    exact Bool.and_false _
  · have eq : y=w := by
      unfold y texEpochTemporaryMirrorEraseMaterial
      rw [ite_eq_right stale]
    rw [eq]
    exact ⟨Bool.eq_false_of_not_eq_true stale,rfl,fun _ _=>rfl,rfl⟩

/-- A distinct candidate startup overlay: the already-paid raw
producer row continues to stamp the short mirror as before, while
selected *pre-deposit* producing modes may remove an old temporary
conjunction on the currently scanned B cell. The finite selector
is fixed at table construction. This definition alone makes no
assertion that any historical raw state belongs to that selector.
No raw write, transition, movement, or physical bill is changed. -/
def texActualStartupMirrorCleanStampTableMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool) :
    Table q a (TexEpochRecordGuideSize r*b) :=
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
  fun q x y =>
    let row:=G q x y
    let w:=if texActualSelectedMirrorDepositOutput base q row.state
      then texEpochMirrorHighStamp D hg row.writeB (decide (row.state.val=base+1))
      else if preMode row.state then texEpochTemporaryMirrorEraseMaterial D hg row.writeB else row.writeB
    ⟨row.state,row.writeA,w,row.moveA,row.moveB⟩

theorem texActualStartupMirrorCleanStampProjectsMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool) :
    TexEpochGuideRowsProject hg raw (texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode) := by
  intro q x y
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
  let row:=G q x y
  let stamp:=texActualSelectedMirrorDepositOutput base q row.state
  let last:=decide (row.state.val=base+1)
  change raw q x (stationarySlotOld (texEpochRecordGuidePos hg) y)=
    ⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hg)
      (if stamp then texEpochMirrorHighStamp D hg row.writeB last
       else if preMode row.state then texEpochTemporaryMirrorEraseMaterial D hg row.writeB else row.writeB),
      row.moveA,row.moveB⟩
  by_cases doStamp : stamp=true
  · rw [ite_eq_left doStamp,(texEpochMirrorHighStampFields D hg row.writeB last).2.2.2]
    exact texEpochEchoGuideLiftProjects hg raw q x y
  · rw [ite_eq_right doStamp]
    by_cases pre : preMode row.state=true
    · rw [ite_eq_left pre,(texEpochTemporaryMirrorEraseFieldsMaterial D hg row.writeB).2.2.2]
      exact texEpochEchoGuideLiftProjects hg raw q x y
    · rw [ite_eq_right pre]
      exact texEpochEchoGuideLiftProjects hg raw q x y

theorem texActualStartupMirrorCleanStampRowMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool)
    (q : Fin q) (x : Fin a) (y : Fin (TexEpochRecordGuideSize r*b)) :
    let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    let row:=G q x y
    let T:=texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode
    texEpochMirrorHighMarker D hg (T q x y).writeB =
      if texActualSelectedMirrorDepositOutput base q row.state then decide (row.state.val=base+1)
      else if preMode row.state then false else texEpochMirrorHighMarker D hg y := by
  intro G row T
  let stamp:=texActualSelectedMirrorDepositOutput base q row.state
  let last:=decide (row.state.val=base+1)
  change texEpochMirrorHighMarker D hg
    (if stamp then texEpochMirrorHighStamp D hg row.writeB last
     else if preMode row.state then texEpochTemporaryMirrorEraseMaterial D hg row.writeB else row.writeB)=
      if stamp then last else if preMode row.state then false else texEpochMirrorHighMarker D hg y
  by_cases doStamp : stamp=true
  · rw [ite_eq_left doStamp,ite_eq_left doStamp]
    exact (texEpochMirrorHighStampFields D hg row.writeB last).1
  · rw [ite_eq_right doStamp,ite_eq_right doStamp]
    by_cases pre : preMode row.state=true
    · rw [ite_eq_left pre,ite_eq_left pre]
      exact (texEpochTemporaryMirrorEraseFieldsMaterial D hg row.writeB).1
    · rw [ite_eq_right pre,ite_eq_right pre]
      unfold texEpochMirrorHighMarker texEpochRecordLeftRead texEpochLaneGuideRead texEpochRecordGuideRead
      have same : stationarySlotPayload (texEpochRecordGuidePos hg) row.writeB=
          stationarySlotPayload (texEpochRecordGuidePos hg) y := by
        unfold row G texOriginalFixedGuidePlaneOldTable
        dsimp only
        exact stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _
      rw [same]

theorem texActualStartupMirrorCleanStampProjectedRunMaterial {q a b k r : Nat}
    (D : (Fin (k+1) → Bool) ≃ Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (preMode : Fin q → Bool)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (t : Nat) :
    texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg)
      (run (texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode) c t)=
      run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c) t :=
  texEpochGuideProjectedRun hg raw (texActualStartupMirrorCleanStampTableMaterial D hg raw base preMode)
    (texActualStartupMirrorCleanStampProjectsMaterial D hg raw base preMode) c t

end TwoTapes.Physical.Preparation
