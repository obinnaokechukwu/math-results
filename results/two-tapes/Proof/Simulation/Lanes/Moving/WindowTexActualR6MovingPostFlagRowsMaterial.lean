module
public import WindowTexActualR6MovingPostStaticBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual failure/last flag producing terminals continue at
the literal countdown bank entrance, range13 index57. -/
def texActualR6MovingPostCountdownEntryMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) {k : Nat}
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 13 ⟨57,by change 57<W.movingWrite; omega⟩

def texActualR6MovingPostFailedFlagOutputMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) {k : Nat}
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k) (i : Fin 6) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  if i=5 then texActualR6MovingPostCountdownEntryMaterial q W width
  else texActualR6MovingPostSubModeMaterial q W 49 (by omega) i

def texActualR6MovingPostLastFlagOutputMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) {k : Nat}
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k) (i : Fin 2) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  if i=1 then texActualR6MovingPostCountdownEntryMaterial q W width
  else texActualR6MovingPostSubModeMaterial q W 55 (by omega) i

theorem texActualR6MovingPostFailedFlagExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 6) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W 49 (by omega) i)
    let row:=C.failedFlag i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostFailedFlagOutputMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 13+(49+i.val) := rfl
  have outside : texActualR6CoreOffsetMaterial W 13+0+49≤z.val := by rw [zv]; omega
  unfold texActualR6MovingPostSuffixMaterial
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ C.success _ _ z x y (Or.inr outside)]
  refine (texActualR6MovingPostSubSuffixExactRowMaterial W 49 (by omega) C.failedFlag
    (fun j=>if j=5 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) _ i x y).trans ?_
  change (⟨texActualR6MovingPostSubRetagMaterial q W 49 (by omega)
      (fun j=>if j=5 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) row.state,
      row.writeA,row.writeB,row.moveA,row.moveB⟩ : Instruction (q+texActualR6CoreExtraMaterial W) a b)=_

  have retag : texActualR6MovingPostSubRetagMaterial q W 49 (by omega)
      (fun j=>if j=5 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) row.state=
      texActualR6MovingPostFailedFlagOutputMaterial q W width row.state := by
    unfold texActualR6MovingPostSubRetagMaterial texActualR6MovingPostFailedFlagOutputMaterial
    by_cases hit:row.state=5 <;> simp [hit]
  rw [retag]

theorem texActualR6MovingPostLastFlagExactRowMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin 2) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W 55 (by omega) i)
    let row:=C.lastFlag i x y
    texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostLastFlagOutputMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 13+(55+i.val) := rfl
  have outside0 : texActualR6CoreOffsetMaterial W 13+0+49≤z.val := by rw [zv]; omega
  have outside49 : texActualR6CoreOffsetMaterial W 13+49+6≤z.val := by rw [zv]; omega
  unfold texActualR6MovingPostSuffixMaterial
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 0 _ C.success _ _ z x y (Or.inr outside0)]
  rw [texActualR6MovingPostSubSuffixOutsideMaterial W 49 _ C.failedFlag _ _ z x y (Or.inr outside49)]
  refine (texActualR6MovingPostSubSuffixExactRowMaterial W 55 (by omega) C.lastFlag
    (fun j=>if j=1 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) _ i x y).trans ?_
  change (⟨texActualR6MovingPostSubRetagMaterial q W 55 (by omega)
      (fun j=>if j=1 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) row.state,
      row.writeA,row.writeB,row.moveA,row.moveB⟩ : Instruction (q+texActualR6CoreExtraMaterial W) a b)=_

  have retag : texActualR6MovingPostSubRetagMaterial q W 55 (by omega)
      (fun j=>if j=1 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) row.state=
      texActualR6MovingPostLastFlagOutputMaterial q W width row.state := by
    unfold texActualR6MovingPostSubRetagMaterial texActualR6MovingPostLastFlagOutputMaterial
    by_cases hit:row.state=1 <;> simp [hit]
  rw [retag]

end TwoTapes.Physical.Preparation
