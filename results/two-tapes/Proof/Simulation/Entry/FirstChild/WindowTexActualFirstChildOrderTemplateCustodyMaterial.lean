module
public import WindowTexActualFirstChildOrderTemplateRowsMaterial
public import WindowTexActualDetectorRepaintCustodyCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal original comparator and reanchor are both
read-only. This exact row law is not inferred from a final pose. -/
theorem texActualFirstChildOrderReadOnlyRowsMaterial {a b : Nat}
    (enter returned : Fin b→Bool) (q : Fin 7) (x : Fin a) (y : Fin b) :
    (texActualFirstChildMarkOrderAndRewindTableMaterial enter returned q x y).writeA=x ∧
    (texActualFirstChildMarkOrderAndRewindTableMaterial enter returned q x y).writeB=y := by
  unfold texActualFirstChildMarkOrderAndRewindTableMaterial
  dsimp only
  split
  · unfold texWindowFirstChildMarkOrderRows
    split
    · split
      · split <;> exact ⟨rfl,rfl⟩
      · split <;> exact ⟨rfl,rfl⟩
    · split
      · split <;> exact ⟨rfl,rfl⟩
      · split
        · split <;> exact ⟨rfl,rfl⟩
        · exact ⟨rfl,rfl⟩
  · split
    · unfold rulerSwapTable signedRulerDriveTable
      dsimp only
      split
      · split <;> exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

/-- Lift the actual sign-specific template row custody across
all thirteen literal physical modes. The comparator and its
positive rewind echo both tapes, and only the chosen template
writer can modify A. Never assert old mutable tuple immutability. -/
theorem texActualFirstChildOrderTemplateCustodyMaterial {a b raw : Nat} {O : Type}
    (F : TexWindowDisplacementTemplateLens a raw) (enter returned : Fin b→Bool)
    (observe : Fin a→O)
    (safe : ∀ reverse,TexRepaintRowCustody observe (texWindowDisplacementTemplateRows F returned reverse)) :
    TexRepaintRowCustody observe (texActualFirstChildOrderTemplateTableMaterial F enter returned) := by
  intro q x y
  let T:=texActualFirstChildOrderTemplateTableMaterial F enter returned
  have order (j : Fin 7) (live : j.val<3∨j=4) :
      observe (T ⟨j.val,by have h:=j.isLt; omega⟩ x y).writeA=observe x ∧
      (T ⟨j.val,by have h:=j.isLt; omega⟩ x y).writeB=y := by
    have row:=texActualFirstChildOrderTemplateOrderRowMaterial F enter returned j live x y
    change T ⟨j.val,by have h:=j.isLt; omega⟩ x y=
      ⟨⟨(texActualFirstChildMarkOrderAndRewindTableMaterial enter returned j x y).state.val,by have h:=(texActualFirstChildMarkOrderAndRewindTableMaterial enter returned j x y).state.isLt; omega⟩,
      (texActualFirstChildMarkOrderAndRewindTableMaterial enter returned j x y).writeA,
      (texActualFirstChildMarkOrderAndRewindTableMaterial enter returned j x y).writeB,
      (texActualFirstChildMarkOrderAndRewindTableMaterial enter returned j x y).moveA,
      (texActualFirstChildMarkOrderAndRewindTableMaterial enter returned j x y).moveB⟩ at row
    rw [row]
    have echo:=texActualFirstChildOrderReadOnlyRowsMaterial enter returned j x y
    exact ⟨congrArg observe echo.1,echo.2⟩
  have author (code : Fin 7) (valid : code=3∨code=6∨code=5) (i : Fin 3) :
      observe (T (texActualFirstChildTemplateModeMaterial code i) x y).writeA=observe x ∧
      (T (texActualFirstChildTemplateModeMaterial code i) x y).writeB=y := by
    have row:=texActualFirstChildOrderTemplateAuthorRowMaterial F enter returned code valid i x y
    change T (texActualFirstChildTemplateModeMaterial code i) x y=
      ⟨texActualFirstChildTemplateModeMaterial code (texWindowDisplacementTemplateRows F returned (decide (code=5)) i x y).state,
      (texWindowDisplacementTemplateRows F returned (decide (code=5)) i x y).writeA,
      (texWindowDisplacementTemplateRows F returned (decide (code=5)) i x y).writeB,
      (texWindowDisplacementTemplateRows F returned (decide (code=5)) i x y).moveA,
      (texWindowDisplacementTemplateRows F returned (decide (code=5)) i x y).moveB⟩ at row
    rw [row]
    exact safe _ i x y
  have cases : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=3 ∨ q.val=4 ∨ q.val=5 ∨ q.val=6 ∨
      q.val=7 ∨ q.val=8 ∨ q.val=9 ∨ q.val=10 ∨ q.val=11 ∨ q.val=12 := by have cap:=q.isLt; omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show q=0 from Fin.ext h]; exact order 0 (Or.inl (by decide))
  · rw [show q=1 from Fin.ext h]; exact order 1 (Or.inl (by decide))
  · rw [show q=2 from Fin.ext h]; exact order 2 (Or.inl (by decide))
  · rw [show q=3 from Fin.ext h]; exact author 3 (Or.inl rfl) 0
  · rw [show q=4 from Fin.ext h]; exact order 4 (Or.inr rfl)
  · rw [show q=5 from Fin.ext h]; exact author 5 (Or.inr (Or.inr rfl)) 0
  · rw [show q=6 from Fin.ext h]; exact author 6 (Or.inr (Or.inl rfl)) 0
  · rw [show q=7 from Fin.ext h]; exact author 3 (Or.inl rfl) 1
  · rw [show q=8 from Fin.ext h]; exact author 3 (Or.inl rfl) 2
  · rw [show q=9 from Fin.ext h]; exact author 6 (Or.inr (Or.inl rfl)) 1
  · rw [show q=10 from Fin.ext h]; exact author 6 (Or.inr (Or.inl rfl)) 2
  · rw [show q=11 from Fin.ext h]; exact author 5 (Or.inr (Or.inr rfl)) 1
  · rw [show q=12 from Fin.ext h]; exact author 5 (Or.inr (Or.inr rfl)) 2

end TwoTapes.Physical.Preparation
