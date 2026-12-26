module
public import WindowTexActualR6MovingFitShiftModeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact fixed local subrange of the original range13 post banks. -/
def texActualR6MovingPostSubLocalMaterial (W : TexActualR6CoreWidthsMaterial)
    {n : Nat} (off : Nat) (room : off+n≤W.movingWrite) (i : Fin n) :
    Fin (texActualR6CoreRangeWidthMaterial W 13) :=
  ⟨off+i.val,by change off+i.val<W.movingWrite; have h:=i.isLt; omega⟩

def texActualR6MovingPostSubModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {n : Nat} (off : Nat) (room : off+n≤W.movingWrite) (i : Fin n) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 13 (texActualR6MovingPostSubLocalMaterial W off room i)

def texActualR6MovingPostSubRetagMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {n : Nat} (off : Nat) (room : off+n≤W.movingWrite)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W))) (i : Fin n) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  match exit i with
  | some target=>target
  | none=>texActualR6MovingPostSubModeMaterial q W off room i

/-- Install literal physical rows and retag only the producing
control state; all symbols and motion fields are exactly the same. -/
def texActualR6MovingPostSubSuffixMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (off : Nat) (room : off+n≤W.movingWrite) (L : Table n a b)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W 13+off≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 13+off+n then
      let i : Fin n:=⟨z.val-(texActualR6CoreOffsetMaterial W 13+off),by omega⟩
      let row:=L i x y
      ⟨texActualR6MovingPostSubRetagMaterial q W off room exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6MovingPostSubSuffixExactRowMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (off : Nat) (room : off+n≤W.movingWrite) (L : Table n a b)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin n) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W 13 (texActualR6MovingPostSubLocalMaterial W off room i)
    let row:=L i x y
    texActualR6MovingPostSubSuffixMaterial W off room L exit rest z x y=
      ⟨texActualR6MovingPostSubRetagMaterial q W off room exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 13+(off+i.val) := rfl
  have hit : texActualR6CoreOffsetMaterial W 13+off≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 13+off+n := by
    rw [zv]
    have lt:=i.isLt
    omega
  unfold texActualR6MovingPostSubSuffixMaterial
  rw [dite_eq_left hit]
  have idxEq (ok : z.val-(texActualR6CoreOffsetMaterial W 13+off)<n) :
      (⟨z.val-(texActualR6CoreOffsetMaterial W 13+off),ok⟩ : Fin n)=i := by
    apply Fin.ext
    change z.val-(texActualR6CoreOffsetMaterial W 13+off)=i.val
    omega
  rw [idxEq]

theorem texActualR6MovingPostSubSuffixOutsideMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (off : Nat) (room : off+n≤W.movingWrite) (L : Table n a b)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b)
    (outside : z.val<texActualR6CoreOffsetMaterial W 13+off ∨
      texActualR6CoreOffsetMaterial W 13+off+n≤z.val) :
    texActualR6MovingPostSubSuffixMaterial W off room L exit rest z x y=rest z x y := by
  have no : ¬(texActualR6CoreOffsetMaterial W 13+off≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W 13+off+n) := by
    rcases outside with h|h <;> omega
  exact dite_eq_right no

/-- Real range9 subsequent moving counter decision (never first
readiness), from original 28+20+14k physical preparation. -/
def texActualR6MovingCurrentDecisionModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 9 ⟨28,by change 28<(28+20)+14*(W.lanes-1+1); omega⟩

/-- The failed moving path reanchors to the real physical failed
clear/scan bank; this is not a success retry. -/
def texActualR6MovingFailedClearModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 7 ⟨0,by change 0<4+21; decide⟩

end TwoTapes.Physical.Preparation
