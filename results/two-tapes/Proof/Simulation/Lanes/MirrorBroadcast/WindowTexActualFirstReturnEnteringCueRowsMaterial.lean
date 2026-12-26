module
public import WindowTexActualEpochClearGuidesOnMeasuredRows
public import WindowGeneralTaggedSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual saved entering cue uses the original lane-guide
coordinate j.castSucc. Read true old logical marks on each
visited record and clear the extra guide. No fresh guide value,
record location or logical displacement is supplied to the table. -/
def texActualFirstReturnEnteringCueBitsMaterial {b k : Nat}
    (mark : Fin b→Fin k→Bool) (w : Fin b) (j : Fin (k+1)) : Bool :=
  if hj : j.val<k then mark w ⟨j.val,hj⟩ else false

def texActualFirstReturnEnteringCuePutMaterial {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (w : Fin (TexEpochRecordGuideSize r*b)) :
    Fin (TexEpochRecordGuideSize r*b) :=
  texEpochLaneGuidePutAll D hg w
    (texActualFirstReturnEnteringCueBitsMaterial mark (stationarySlotOld (texEpochRecordGuidePos hg) w))

def texActualFirstReturnEnteringCueTableMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>
    let row:=taggedSeekTable .b .forward (fun _ : Fin a=>false) recordEnd q x
      (stationarySlotOld (texEpochRecordGuidePos hg) y)
    ⟨row.state,row.writeA,texActualFirstReturnEnteringCuePutMaterial D hg mark y,row.moveA,row.moveB⟩

theorem texActualFirstReturnEnteringCuePutFieldsMaterial {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (w : Fin (TexEpochRecordGuideSize r*b)) :
    let out:=texActualFirstReturnEnteringCuePutMaterial D hg mark w
    (∀ j,texEpochLaneGuideRead D hg out j=texActualFirstReturnEnteringCueBitsMaterial mark
      (stationarySlotOld (texEpochRecordGuidePos hg) w) j) ∧
    texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w ∧
    stationarySlotOld (texEpochRecordGuidePos hg) out=stationarySlotOld (texEpochRecordGuidePos hg) w :=
  let held:=texEpochLaneGuidePutAllFields D hg w
    (texActualFirstReturnEnteringCueBitsMaterial mark (stationarySlotOld (texEpochRecordGuidePos hg) w))
  ⟨held.1,held.2.1,held.2.2.1⟩

/-- Exact old raw seek projection: the new actual write changes only
the selected outer cue plane. Entire original raw B data and
recordEnd remain the original physical scanned word. -/
theorem texActualFirstReturnEnteringCueProjectsMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool) :
    TexEpochGuideRowsProject hg (taggedSeekTable .b .forward (fun _ : Fin a=>false) recordEnd)
      (texActualFirstReturnEnteringCueTableMaterial D hg mark recordEnd) := by
  intro q x y
  let w:=stationarySlotOld (texEpochRecordGuidePos hg) y
  let row:=taggedSeekTable .b .forward (fun _ : Fin a=>false) recordEnd q x w
  have held := (texActualFirstReturnEnteringCuePutFieldsMaterial D hg mark y).2.2
  change row=⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hg)
    (texActualFirstReturnEnteringCuePutMaterial D hg mark y),row.moveA,row.moveB⟩
  rw [held]
  have raw : row.writeB=w := by
    unfold row taggedSeekTable
    split
    · split <;> rfl
    · rfl
  calc
    row=⟨row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by cases row; rfl
    _=⟨row.state,row.writeA,w,row.moveA,row.moveB⟩ := congrArg (fun v : Fin b=>(⟨row.state,row.writeA,v,row.moveA,row.moveB⟩ : Instruction 2 a b)) raw

end TwoTapes.Physical.Preparation
