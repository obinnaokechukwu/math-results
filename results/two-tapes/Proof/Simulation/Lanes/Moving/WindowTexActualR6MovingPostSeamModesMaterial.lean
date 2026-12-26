module
public import WindowTexActualR6PostBankDescriptorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact finite output re-tag of a descriptor, not a new machine. -/
def texActualR6PostOutputModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) (id : Fin 9)
    (i : Fin (texActualR6PostBankDescriptorMaterial (q:=q) W width C id).n) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C id
  texActualR6MovingPostSubRetagMaterial q W B.off B.room B.exit i

theorem texActualR6PostFailFlagCountdownSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 1 ⟨5,by change 5<6; decide⟩=
      texActualR6PostOutputModeMaterial (q:=q) W width C 3 ⟨0,by change 0<17; decide⟩ := by
  rfl

theorem texActualR6PostLastFlagCountdownSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 2 ⟨1,by change 1<2; decide⟩=
      texActualR6PostOutputModeMaterial (q:=q) W width C 3 ⟨0,by change 0<17; decide⟩ := by
  rfl

theorem texActualR6PostCountdownWallSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 3 ⟨15,by change 15<17; decide⟩=
      texActualR6PostOutputModeMaterial (q:=q) W width C 4 ⟨0,by change 0<10; decide⟩ := by
  rfl

theorem texActualR6PostWallWritebackSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 4 ⟨9,by change 9<10; decide⟩=
      texActualR6PostOutputModeMaterial (q:=q) W width C 5 ⟨0,by change 0<(k+116)*(k-1+1); exact Nat.mul_pos (by omega) (by omega)⟩ := by
  have h:1≤k-1+1:=by omega
  have hmul:(k+116)*1≤(k+116)*(k-1+1):=Nat.mul_le_mul_left _ h
  rw [Nat.mul_one] at hmul
  have wb:2<texActualR6MovingPostWritebackCountMaterial k:=by
    unfold texActualR6MovingPostWritebackCountMaterial
    omega
  have no:¬(0+2=texActualR6MovingPostWritebackCountMaterial k ∨ 0+1=texActualR6MovingPostWritebackCountMaterial k):=by omega
  unfold texActualR6PostOutputModeMaterial texActualR6MovingPostSubRetagMaterial
  change texActualR6CoreModeMaterial q W 13 ⟨84,by change 84<W.movingWrite; omega⟩=
    (match (if 0+2=texActualR6MovingPostWritebackCountMaterial k ∨
      0+1=texActualR6MovingPostWritebackCountMaterial k then
        some (texActualR6CoreModeMaterial q W 13 ⟨84+texActualR6MovingPostWritebackCountMaterial k,by change 84+texActualR6MovingPostWritebackCountMaterial k<W.movingWrite; omega⟩) else none) with
      | some target=>target | none=>texActualR6CoreModeMaterial q W 13 ⟨84,by change 84<W.movingWrite; omega⟩)
  rw [ite_eq_right no]

theorem texActualR6PostDecisionFailedReanchorSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 6 ⟨15,by change 15<20; decide⟩=
      texActualR6PostOutputModeMaterial (q:=q) W width C 7 ⟨0,by change 0<6; decide⟩ := by
  rfl

theorem texActualR6PostDecisionLastHomeSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 6 ⟨19,by change 19<20; decide⟩=
      texActualR6PostOutputModeMaterial (q:=q) W width C 8 ⟨0,by change 0<2; decide⟩ := by
  rfl

theorem texActualR6PostWritebackDecisionSeamModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b)
    (i : Fin (texActualR6PostBankDescriptorMaterial (q:=q) W width C 5).n)
    (terminal : i.val+2=texActualR6MovingPostWritebackCountMaterial k ∨
      i.val+1=texActualR6MovingPostWritebackCountMaterial k) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 5 i=
      texActualR6PostOutputModeMaterial (q:=q) W width C 6 ⟨0,by change 0<20; decide⟩ := by
  unfold texActualR6PostOutputModeMaterial texActualR6MovingPostSubRetagMaterial
  change (match (if i.val+2=texActualR6MovingPostWritebackCountMaterial k ∨
      i.val+1=texActualR6MovingPostWritebackCountMaterial k then some (_ : Fin (q+texActualR6CoreExtraMaterial W)) else none) with
      | some target=>target | none=>_)=_
  rw [ite_eq_left terminal]
  rfl

theorem texActualR6PostFailedReanchorExitModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 7 ⟨5,by change 5<6; decide⟩=
    texActualR6MovingFailedClearModeMaterial q W := by
  rfl

theorem texActualR6PostLastHomeExitModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 8 ⟨1,by change 1<2; decide⟩=
    texActualR6ReturnedModeMaterial q W := by
  rfl

theorem texActualR6PostSuccessExitModeMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) :
    texActualR6PostOutputModeMaterial (q:=q) W width C 0 ⟨48,by change 48<49; decide⟩=
    texActualR6MovingCurrentDecisionModeMaterial q W := by
  rfl

end TwoTapes.Physical.Preparation
