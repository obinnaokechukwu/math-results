module
public import WindowTexActualEpochClearGuidesOnMeasuredRows
public import WindowTexActualEpochMirrorHighDeposit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Original local W endpoint flags are distinct fields on
parent-owned scratch. They never form the temporary mirror
conjunction. Preserve the entire original raw packed word. -/
def texActualEnlargedLocalGuidePutMaterial {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (left high : Bool) :
    Fin (TexEpochRecordGuideSize r*b) :=
  texEpochRecordLeftPut hg
    (texEpochLaneGuidePutAll D hg w (fun j=>decide (j=Fin.last k) && high)) left

theorem texActualEnlargedLocalGuidePutFieldsMaterial {b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (left high : Bool) :
    let y:=texActualEnlargedLocalGuidePutMaterial D hg w left high
    texEpochRecordLeftRead hg y=left ∧
    (∀ j,texEpochLaneGuideRead D hg y j=(decide (j=Fin.last k)&&high)) ∧
    stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) w ∧
    texEpochMirrorHighMarker D hg y=(left&&high) := by
  intro y
  let mid:=texEpochLaneGuidePutAll D hg w (fun j=>decide (j=Fin.last k)&&high)
  have lanes:=texEpochLaneGuidePutAllFields D hg w (fun j=>decide (j=Fin.last k)&&high)
  have edge:=texEpochRecordLeftPutFields hg mid left
  have same : texEpochRecordGuideRead hg y=texEpochRecordGuideRead hg mid := edge.2.1
  have all (j : Fin (k+1)) : texEpochLaneGuideRead D hg y j=(decide (j=Fin.last k)&&high) := by
    unfold texEpochLaneGuideRead
    rw [same]
    exact lanes.1 j
  have raw : stationarySlotOld (texEpochRecordGuidePos hg) y=stationarySlotOld (texEpochRecordGuidePos hg) w :=
    edge.2.2.trans lanes.2.2.1
  have leftHeld : texEpochRecordLeftRead hg y=left := edge.1
  refine ⟨leftHeld,all,raw,?_⟩
  unfold texEpochMirrorHighMarker
  rw [leftHeld,all]
  rw [show decide (Fin.last k=Fin.last k)=true from decide_eq_true rfl]
  cases high
  · rfl
  · rfl

/-- A fixed physical placement forward row outputs either the
local forward-live or its first-stop state. The previous bank
terminal may directly produce the first row; select the output
state rather than assuming an intermediate mode0. Only the
original short-pair phase at base+18 is included. -/
def texActualEnlargedPlacementProducedBlockMaterial {q : Nat} (base n : Nat) (after : Fin q) : Option Nat :=
  let off:=after.val-(base+18)
  let b:=off/4
  if base+18≤after.val ∧ b≤n ∧ off%4≤1 then some b else none

theorem texActualEnlargedPlacementProducedBlockAtMaterial {q : Nat}
    (base n j : Nat) (after : Fin q) (hj : j≤n)
    (row : after.val=base+18+4*j ∨ after.val=base+18+4*j+1) :
    texActualEnlargedPlacementProducedBlockMaterial base n after=some j := by
  unfold texActualEnlargedPlacementProducedBlockMaterial
  dsimp only
  have off : base+18≤after.val := by omega
  have b : (after.val-(base+18))/4=j := by omega
  have phase : (after.val-(base+18))%4≤1 := by omega
  rw [ite_eq_left ⟨off,by rw [b]; exact hj,phase⟩,b]

theorem texActualEnlargedPlacementProducedBlockExactMaterial {q : Nat}
    (base n j : Nat) (after : Fin q)
    (someBlock : texActualEnlargedPlacementProducedBlockMaterial base n after=some j) :
    j≤n ∧ (after.val=base+18+4*j ∨ after.val=base+18+4*j+1) := by
  unfold texActualEnlargedPlacementProducedBlockMaterial at someBlock
  dsimp only at someBlock
  split at someBlock
  · rename_i h
    have eq := Option.some.inj someBlock
    rw [eq] at h
    exact ⟨h.2.1,by omega⟩
  · contradiction

/-- New fixed outer row overlay: only actual placement forward
producers receive local flags. At actual short-low of block0
write W-left, at short-low of block6 write W-high, all other
visits clear the local guide component. Other rows are EXACT
the input actual bank. No raw instruction or tick changes. -/
def texActualEnlargedPlacementLocalGuideTableMaterial {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (base n : Nat)
    (shortLow : Fin a→Bool) (actual : Table q a (TexEpochRecordGuideSize r*b)) :
    Table q a (TexEpochRecordGuideSize r*b) :=
  fun i x y=>
    let old:=actual i x y
    match texActualEnlargedPlacementProducedBlockMaterial base n old.state with
    | none=>old
    | some j=>⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
        (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x),old.moveA,old.moveB⟩

theorem texActualEnlargedPlacementLocalGuideRowsProjectMaterial {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (base n : Nat)
    (shortLow : Fin a→Bool) (raw : Table q a b)
    (actual : Table q a (TexEpochRecordGuideSize r*b))
    (rows : TexEpochGuideRowsProject hg raw actual) :
    TexEpochGuideRowsProject hg raw (texActualEnlargedPlacementLocalGuideTableMaterial D hg base n shortLow actual) := by
  intro i x y
  let old:=actual i x y
  let T:=texActualEnlargedPlacementLocalGuideTableMaterial D hg base n shortLow actual
  change raw i x (stationarySlotOld (texEpochRecordGuidePos hg) y)=
    ⟨(T i x y).state,(T i x y).writeA,stationarySlotOld (texEpochRecordGuidePos hg) (T i x y).writeB,(T i x y).moveA,(T i x y).moveB⟩
  cases h : texActualEnlargedPlacementProducedBlockMaterial base n old.state with
  | none =>
    have row : T i x y=old := by unfold T texActualEnlargedPlacementLocalGuideTableMaterial; dsimp only; rw [show texActualEnlargedPlacementProducedBlockMaterial base n (actual i x y).state=none from h]
    rw [row]
    exact rows i x y
  | some j =>
    have row : T i x y=⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
        (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x),old.moveA,old.moveB⟩ := by
      unfold T texActualEnlargedPlacementLocalGuideTableMaterial
      dsimp only
      rw [show texActualEnlargedPlacementProducedBlockMaterial base n (actual i x y).state=some j from h]
    rw [row]
    have rawHeld:=(texActualEnlargedLocalGuidePutFieldsMaterial D hg old.writeB
      (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x)).2.2.1
    rw [rawHeld]
    exact rows i x y

theorem texActualEnlargedPlacementLocalGuideProjectedRunMaterial {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (base n : Nat)
    (shortLow : Fin a→Bool) (raw : Table q a b)
    (actual : Table q a (TexEpochRecordGuideSize r*b))
    (rows : TexEpochGuideRowsProject hg raw actual)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (t : Nat) :
    texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg)
      (run (texActualEnlargedPlacementLocalGuideTableMaterial D hg base n shortLow actual) c t)=
      run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c) t :=
  texEpochGuideProjectedRun hg raw _ (texActualEnlargedPlacementLocalGuideRowsProjectMaterial D hg base n shortLow raw actual rows) c t

end TwoTapes.Physical.Preparation
