module
public import WindowTexActualR6StartupRightCornerLocalRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual B-suffix mode insertion in the same literal V=full,A-home,H,B.
Its terminal is the real native startup terminal, not a guessed
historical absolute state number. -/
def texActualR6StartupBpLocalModeMaterial (W : TexActualR6CoreWidthsMaterial)
    (i : Fin (2+(4*(W.blocks+2)+16)+3)) : Fin (texActualR6CoreRangeWidthMaterial W 0) :=
  phaseSpliceNewMode W.startupModes (phaseSpliceNewMode (2+3) i)

theorem texActualR6StartupBpLocalModeValMaterial (W : TexActualR6CoreWidthsMaterial)
    (i : Fin (2+(4*(W.blocks+2)+16)+3)) :
    (texActualR6StartupBpLocalModeMaterial W i).val=W.startupModes+5+i.val := by
  change W.startupModes+(5+i.val)=W.startupModes+5+i.val
  omega

theorem texActualR6StartupBpLocalTerminalMaterial (W : TexActualR6CoreWidthsMaterial) :
    texActualR6StartupBpLocalModeMaterial W (phaseSpliceNewMode (2+(4*(W.blocks+2)+16)) (2:Fin 3))=
      texActualR6StartupTerminalLocalMaterial W := rfl

/-- H2 itself pays the first B row, and each actual B row lifts into
V. There is no synthetic transition at the H/B seam. The original
native outer terminal override is handled separately in the fixed
global R6 rows. -/
theorem texActualR6StartupVBpRowsMaterial {a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b) :
    let V:=texActualR6StartupVMaterial W full allocatorStop oldA H B
    let mode:=texActualR6StartupBpLocalModeMaterial W
    (∀ x y,let row:=B 0 x y
      V (texActualR6StartupRightCornerLocalModeMaterial W 2) x y=
        ⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i : Fin (2+(4*(W.blocks+2)+16)+3),∀ x y,let row:=B i x y
      V (mode i) x y=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro V mode
  let width:=2+(4*(W.blocks+2)+16)+3
  let J:=phaseSpliceTable oldA H (1:Fin 2) (0:Fin 3)
  let homes:=phaseSpliceTable J B (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin width)
  constructor
  · intro x y row
    let hmode:=phaseSpliceOldMode width (phaseSpliceNewMode 2 (2:Fin 3))
    have hHome : homes hmode x y=⟨phaseSpliceNewMode (2+3) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=
      texActualPhaseSpliceHandoffRowMaterial J B (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin width) x y
    have hV:=texActualPhaseSpliceNewRowMaterial full homes allocatorStop 0 hmode x y
    change V (texActualR6StartupRightCornerLocalModeMaterial W 2) x y=
      ⟨phaseSpliceNewMode W.startupModes (homes hmode x y).state,
        (homes hmode x y).writeA,(homes hmode x y).writeB,(homes hmode x y).moveA,(homes hmode x y).moveB⟩ at hV
    rw [hHome] at hV
    exact hV
  · intro i x y row
    let bmode:=phaseSpliceNewMode (2+3) i
    have hHome : homes bmode x y=⟨phaseSpliceNewMode (2+3) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=
      texActualPhaseSpliceNewRowMaterial J B (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin width) i x y
    have hV:=texActualPhaseSpliceNewRowMaterial full homes allocatorStop 0 bmode x y
    change V (mode i) x y=
      ⟨phaseSpliceNewMode W.startupModes (homes bmode x y).state,
        (homes bmode x y).writeA,(homes bmode x y).writeB,(homes bmode x y).moveA,(homes bmode x y).moveB⟩ at hV
    rw [hHome] at hV
    exact hV

end TwoTapes.Physical.Preparation
