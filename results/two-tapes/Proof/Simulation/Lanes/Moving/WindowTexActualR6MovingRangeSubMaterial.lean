module
public import WindowTexActualR6MovingFitShiftModeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed local subrange of a chosen actual R6 physical bank.
Only finite producing-mode retag and field-preserving row embedding. -/
def texActualR6MovingRangeSubLocalMaterial (W : TexActualR6CoreWidthsMaterial) (bankIdx : Fin 23)
    {n : Nat} (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val) (i : Fin n) :
    Fin (texActualR6CoreRangeWidthMaterial W bankIdx.val) :=
  ⟨off+i.val,by have h:=i.isLt; omega⟩

def texActualR6MovingRangeSubModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) (bankIdx : Fin 23)
    {n : Nat} (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val) (i : Fin n) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)

def texActualR6MovingRangeSubRetagMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) (bankIdx : Fin 23)
    {n : Nat} (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W))) (i : Fin n) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  match exit i with
  | some target=>target
  | none=>texActualR6MovingRangeSubModeMaterial q W bankIdx off room i

/-- Install literal physical rows and retag only the producing
control state; all symbols and motion fields are exactly the same. -/
def texActualR6MovingRangeSubSuffixMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial) (bankIdx : Fin 23)
    (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val) (L : Table n a b)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W bankIdx.val+off≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W bankIdx.val+off+n then
      let i : Fin n:=⟨z.val-(texActualR6CoreOffsetMaterial W bankIdx.val+off),by omega⟩
      let row:=L i x y
      ⟨texActualR6MovingRangeSubRetagMaterial q W bankIdx off room exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6MovingRangeSubSuffixExactRowMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial) (bankIdx : Fin 23)
    (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val) (L : Table n a b)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin n) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W bankIdx (texActualR6MovingRangeSubLocalMaterial W bankIdx off room i)
    let row:=L i x y
    texActualR6MovingRangeSubSuffixMaterial W bankIdx off room L exit rest z x y=
      ⟨texActualR6MovingRangeSubRetagMaterial q W bankIdx off room exit row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W bankIdx.val+(off+i.val) := rfl
  have hit : texActualR6CoreOffsetMaterial W bankIdx.val+off≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W bankIdx.val+off+n := by
    rw [zv]
    have lt:=i.isLt
    omega
  unfold texActualR6MovingRangeSubSuffixMaterial
  rw [dite_eq_left hit]
  have idxEq (ok : z.val-(texActualR6CoreOffsetMaterial W bankIdx.val+off)<n) :
      (⟨z.val-(texActualR6CoreOffsetMaterial W bankIdx.val+off),ok⟩ : Fin n)=i := by
    apply Fin.ext
    change z.val-(texActualR6CoreOffsetMaterial W bankIdx.val+off)=i.val
    omega
  rw [idxEq]

theorem texActualR6MovingRangeSubSuffixOutsideMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial) (bankIdx : Fin 23)
    (off : Nat) (room : off+n≤texActualR6CoreRangeWidthMaterial W bankIdx.val) (L : Table n a b)
    (exit : Fin n→Option (Fin (q+texActualR6CoreExtraMaterial W)))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b)
    (outside : z.val<texActualR6CoreOffsetMaterial W bankIdx.val+off ∨
      texActualR6CoreOffsetMaterial W bankIdx.val+off+n≤z.val) :
    texActualR6MovingRangeSubSuffixMaterial W bankIdx off room L exit rest z x y=rest z x y := by
  have no : ¬(texActualR6CoreOffsetMaterial W bankIdx.val+off≤z.val ∧ z.val<texActualR6CoreOffsetMaterial W bankIdx.val+off+n) := by
    rcases outside with h|h <;> omega
  exact dite_eq_right no


end TwoTapes.Physical.Preparation
