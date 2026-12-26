module
public import WindowTexActualR6MovingPostRowsSuccessCountdownWallMaterial
public import WindowTexActualR6MovingPostRowsWritebackDecisionMaterial
public import WindowTexActualR6MovingPostRowsFailedReanchorLastHomeMaterial
public import WindowTexActualR6MovingPostFlagRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Proof-interface for one of the nine literal physical post
subranges, including its exact finite output retag. It is not
an extra machine mode or runtime bank-selector. -/
structure TexActualR6PostBankDescriptorMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) (a b : Nat) where
  n : Nat
  off : Nat
  room : off+n≤W.movingWrite
  bank : Table n a b
  exit : Fin n → Option (Fin (q+texActualR6CoreExtraMaterial W))

/-- The literal original nine post banks in source order. -/
def texActualR6PostBankDescriptorMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) (id : Fin 9) :
    TexActualR6PostBankDescriptorMaterial q W a b :=
  let wb:=texActualR6MovingPostWritebackCountMaterial k
  have size:W.movingWrite=112+wb:=width
  match id.val with
  | 0 => ⟨49,0,by omega,C.success,fun j=>if j=48 then some (texActualR6MovingCurrentDecisionModeMaterial q W) else none⟩
  | 1 => ⟨6,49,by omega,C.failedFlag,fun j=>if j=5 then some (texActualR6CoreModeMaterial q W 13 ⟨57,by change 57<W.movingWrite; omega⟩) else none⟩
  | 2 => ⟨2,55,by omega,C.lastFlag,fun j=>if j=1 then some (texActualR6CoreModeMaterial q W 13 ⟨57,by change 57<W.movingWrite; omega⟩) else none⟩
  | 3 => ⟨17,57,by omega,C.countdown,fun j=>if j=15 then some (texActualR6CoreModeMaterial q W 13 ⟨74,by change 74<W.movingWrite; omega⟩) else none⟩
  | 4 => ⟨10,74,by omega,C.wall,fun j=>if j=9 then some (texActualR6CoreModeMaterial q W 13 ⟨84,by change 84<W.movingWrite; omega⟩) else none⟩
  | 5 => ⟨wb,84,by omega,C.writeback,fun j=>if j.val+2=wb ∨ j.val+1=wb then some (texActualR6CoreModeMaterial q W 13 ⟨84+wb,by change 84+wb<W.movingWrite; omega⟩) else none⟩
  | 6 => ⟨20,(84+wb),by omega,C.decision,fun j=>if j=15 then some (texActualR6CoreModeMaterial q W 13 ⟨104+wb,by change 104+wb<W.movingWrite; omega⟩) else if j=19 then some (texActualR6CoreModeMaterial q W 13 ⟨110+wb,by change 110+wb<W.movingWrite; omega⟩) else none⟩
  | 7 => ⟨6,(104+wb),by omega,C.failedReanchor,fun j=>if j=5 then some (texActualR6MovingFailedClearModeMaterial q W) else none⟩
  | _ => ⟨2,(110+wb),by omega,C.lastHome,fun j=>if j=1 then some (texActualR6ReturnedModeMaterial q W) else none⟩

/-- Every descriptor is the already verified literal physical
subrange of the actual installed post suffix, not a replacement
controller. -/
theorem texActualR6PostBankDescriptorRowsMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) (id : Fin 9)
    (rest : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b → Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C id
    ∀ (i:Fin B.n) x y,
      let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W B.off B.room i)
      let row:=B.bank i x y
      texActualR6MovingPostSuffixMaterial W width C rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W B.off B.room B.exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  have vals:id.val=0∨id.val=1∨id.val=2∨id.val=3∨id.val=4∨id.val=5∨id.val=6∨id.val=7∨id.val=8:=by have h:=id.isLt; omega
  rcases vals with z0|z1|z2|z3|z4|z5|z6|z7|z8
  · have eq:id=(0:Fin 9):=Fin.ext z0
    subst id
    intro B i x y z row
    exact texActualR6MovingPostSuccessExactRowMaterial W width C rest i x y
  · have eq:id=(1:Fin 9):=Fin.ext z1
    subst id
    intro B i x y z row
    have h:=texActualR6MovingPostFailedFlagExactRowMaterial W width C rest i x y
    let localState:Fin 6:=row.state
    have retag:texActualR6MovingPostSubRetagMaterial q W B.off B.room B.exit row.state=
        texActualR6MovingPostFailedFlagOutputMaterial q W width localState:=by
      change texActualR6MovingPostSubRetagMaterial (n:=6) q W 49 (by omega)
        (fun j=>if j=5 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) localState=_
      unfold texActualR6MovingPostSubRetagMaterial texActualR6MovingPostFailedFlagOutputMaterial
      by_cases hit:localState=5 <;> simp [hit]
    rw [retag]
    exact h
  · have eq:id=(2:Fin 9):=Fin.ext z2
    subst id
    intro B i x y z row
    have h:=texActualR6MovingPostLastFlagExactRowMaterial W width C rest i x y
    let localState:Fin 2:=row.state
    have retag:texActualR6MovingPostSubRetagMaterial q W B.off B.room B.exit row.state=
        texActualR6MovingPostLastFlagOutputMaterial q W width localState:=by
      change texActualR6MovingPostSubRetagMaterial (n:=2) q W 55 (by omega)
        (fun j=>if j=1 then some (texActualR6MovingPostCountdownEntryMaterial q W width) else none) localState=_
      unfold texActualR6MovingPostSubRetagMaterial texActualR6MovingPostLastFlagOutputMaterial
      by_cases hit:localState=1 <;> simp [hit]
    rw [retag]
    exact h
  · have eq:id=(3:Fin 9):=Fin.ext z3
    subst id
    intro B i x y z row
    exact texActualR6MovingPostCountdownExactRowMaterial W width C rest i x y
  · have eq:id=(4:Fin 9):=Fin.ext z4
    subst id
    intro B i x y z row
    exact texActualR6MovingPostWallExactRowMaterial W width C rest i x y
  · have eq:id=(5:Fin 9):=Fin.ext z5
    subst id
    intro B i x y z row
    exact texActualR6MovingPostWritebackExactRowMaterial W width C rest i x y
  · have eq:id=(6:Fin 9):=Fin.ext z6
    subst id
    intro B i x y z row
    exact texActualR6MovingPostDecisionExactRowMaterial W width C rest i x y
  · have eq:id=(7:Fin 9):=Fin.ext z7
    subst id
    intro B i x y z row
    exact texActualR6MovingPostFailedReanchorExactRowMaterial W width C rest i x y
  · have eq:id=(8:Fin 9):=Fin.ext z8
    subst id
    intro B i x y z row
    exact texActualR6MovingPostLastHomeExactRowMaterial W width C rest i x y

end TwoTapes.Physical.Preparation
