module
public import WindowTexActualEpochMirrorHighDeposit

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Fixed producing-row selector for the two embedded deposit modes.
The actual width-table splice preserves old mode values. The first
deposit tick can be produced directly by the placement terminal,
so selection reads the *produced* mode, not a guessed pre-mode.
An idle terminal row is never a new creator. -/
def texActualSelectedMirrorDepositOutput {q : Nat} (base : Nat) (before after : Fin q) : Bool :=
  decide (after.val=base ∨ (after.val=base+1 ∧ before.val≠base+1))

/-- Actual raw table's selected outer stamp. No raw row, state,
A writer, movement or clock changes. Outside the real two-mode
producer the already-authored outer guide is echoed. -/
def texActualSelectedStartupMirrorStampTable {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) : Table q a (TexEpochRecordGuideSize r*b) :=
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
  fun q x y =>
    let row:=G q x y
    let w:=if texActualSelectedMirrorDepositOutput base q row.state
      then texEpochMirrorHighStamp D hg row.writeB (decide (row.state.val=base+1))
      else row.writeB
    ⟨row.state,row.writeA,w,row.moveA,row.moveB⟩

theorem texActualSelectedStartupMirrorStampProjects {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) :
    TexEpochGuideRowsProject hg raw (texActualSelectedStartupMirrorStampTable D hg raw base) := by
  intro q x y
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
  let row:=G q x y
  let stamp:=texActualSelectedMirrorDepositOutput base q row.state
  let last:=decide (row.state.val=base+1)
  change raw q x (stationarySlotOld (texEpochRecordGuidePos hg) y)=
    ⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hg)
      (if stamp then texEpochMirrorHighStamp D hg row.writeB last else row.writeB),row.moveA,row.moveB⟩
  by_cases doStamp : stamp=true
  · rw [ite_eq_left doStamp,(texEpochMirrorHighStampFields D hg row.writeB last).2.2.2]
    exact texEpochEchoGuideLiftProjects hg raw q x y
  · rw [ite_eq_right doStamp]
    exact texEpochEchoGuideLiftProjects hg raw q x y

theorem texActualSelectedStartupMirrorStampRow {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat) (q : Fin q) (x : Fin a) (y : Fin (TexEpochRecordGuideSize r*b)) :
    let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) raw
    let row:=G q x y
    let T:=texActualSelectedStartupMirrorStampTable D hg raw base
    texEpochMirrorHighMarker D hg (T q x y).writeB =
      if texActualSelectedMirrorDepositOutput base q row.state then decide (row.state.val=base+1)
      else texEpochMirrorHighMarker D hg y := by
  intro G row T
  let stamp:=texActualSelectedMirrorDepositOutput base q row.state
  let last:=decide (row.state.val=base+1)
  change texEpochMirrorHighMarker D hg
    (if stamp then texEpochMirrorHighStamp D hg row.writeB last else row.writeB)=
      if stamp then last else texEpochMirrorHighMarker D hg y
  by_cases doStamp : stamp=true
  · rw [ite_eq_left doStamp,ite_eq_left doStamp]
    exact (texEpochMirrorHighStampFields D hg row.writeB last).1
  · rw [ite_eq_right doStamp,ite_eq_right doStamp]
    unfold texEpochMirrorHighMarker texEpochRecordLeftRead texEpochLaneGuideRead texEpochRecordGuideRead
    have same : stationarySlotPayload (texEpochRecordGuidePos hg) row.writeB=
        stationarySlotPayload (texEpochRecordGuidePos hg) y := by
      unfold row G texOriginalFixedGuidePlaneOldTable
      dsimp only
      exact stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _
    rw [same]

theorem texActualSelectedStartupMirrorProjectedRun {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) (base : Nat)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (t : Nat) :
    texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg)
      (run (texActualSelectedStartupMirrorStampTable D hg raw base) c t)=
      run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c) t :=
  texEpochGuideProjectedRun hg raw (texActualSelectedStartupMirrorStampTable D hg raw base)
    (texActualSelectedStartupMirrorStampProjects D hg raw base) c t

/-- Exact fixed deposit offset in selected original measured table:
Fin146 old startup, actual 18+4(k+1) placement, then two deposit modes.
No runtime length appears in this selector. -/
def texActualSelectedMirrorDepositBase (k : Nat) : Nat :=
  146+(18+4*(k+1))

def texActualSelectedStartupMirrorOuterTable {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (raw : Table q a b) : Table q a (TexEpochRecordGuideSize r*b) :=
  texActualSelectedStartupMirrorStampTable D hg raw (texActualSelectedMirrorDepositBase k)

theorem texActualSelectedStartupMirrorOuterProjects {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (raw : Table q a b) :
    TexEpochGuideRowsProject hg raw (texActualSelectedStartupMirrorOuterTable D hg raw) :=
  texActualSelectedStartupMirrorStampProjects D hg raw (texActualSelectedMirrorDepositBase k)

end TwoTapes.Physical.Preparation
