module
public import WindowTexActualR6StaticBankLayoutMaterial
public import WindowTexActualEpochStaticBankRangesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual old A-home (2), right-corner (3), and B reverse suffix
(2 + (4*(blocks+2)+16) + 3) are combined in their original order.
The full startup bank is selected once, with its actual allocator stop.
This is a literal table construction, not a reachability premise. -/
def texActualR6StartupVMaterial {a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b) :
    Table (texActualR6CoreRangeWidthMaterial W 0) a b :=
  let J := phaseSpliceTable oldA H (1:Fin 2) (0:Fin 3)
  let homes := phaseSpliceTable J B (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin (2+(4*(W.blocks+2)+16)+3))
  phaseSpliceTable full homes allocatorStop 0

/-- End of the original B suffix: terminal 2 of its final three-state
right-corner phase, embedded after the actual full, two A-home, and
three H rows. No arbitrary terminal selector is supplied. -/
def texActualR6StartupTerminalLocalMaterial (W : TexActualR6CoreWidthsMaterial) :
    Fin (texActualR6CoreRangeWidthMaterial W 0) :=
  phaseSpliceNewMode W.startupModes
    (phaseSpliceNewMode (2+3) (phaseSpliceNewMode (2+(4*(W.blocks+2)+16)) (2:Fin 3)))

/-- Literal hStop in the sentinel-replayed actual suffix of the original
positive startup source, where the A-home phase has one extra mode.
Its four-mode outer prefix is followed by the same actual B suffix. -/
def texActualR6SuffixTerminalLocalMaterial (W : TexActualR6CoreWidthsMaterial) :
    Fin (4+(2+(4*(W.blocks+2)+16)+3)) :=
  phaseSpliceNewMode 4 (phaseSpliceNewMode (2+(4*(W.blocks+2)+16)) (2:Fin 3))

/-- The two terminal indices refer to the same final B row. The V
address lies one local row after the suffix address once the full
startup offset is removed. This is numeric correspondence, not a
claim that historical unavailable embedding functions coincide. -/
theorem texActualR6StartupTerminalCrosswalkMaterial (W : TexActualR6CoreWidthsMaterial) :
    (texActualR6StartupTerminalLocalMaterial W).val =
      W.startupModes+1+(texActualR6SuffixTerminalLocalMaterial W).val ∧
    (texActualR6StartupTerminalLocalMaterial W).val+1 =
      texActualR6CoreRangeWidthMaterial W 0 := by
  constructor
  · change W.startupModes+(2+3+(2+(4*(W.blocks+2)+16)+2)) =
      W.startupModes+1+(4+(2+(4*(W.blocks+2)+16)+2))
    omega
  · change W.startupModes+(2+3+(2+(4*(W.blocks+2)+16)+2))+1 =
      W.startupModes+((2+3)+(2+(4*(W.blocks+2)+16)+3))
    omega

/-- The actual startup bank mounts at numeric offset 0. At its literal
terminal only, one real stationary row enters the actual next mode.
Other rows are the literal V instructions, with unchanged writes/moves. -/
def texActualR6StartupBankMaterial {q a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b)
    (next : Fin (q+texActualR6CoreExtraMaterial W)) :
    TexActualEpochStaticBankMaterial q (texActualR6CoreExtraMaterial W) a b :=
  ⟨texActualR6CoreRangeWidthMaterial W 0,0,
    by
      have fit := texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 0 23 (by decide)
      exact fit,
    texActualR6StartupVMaterial W full allocatorStop oldA H B,
    ⟨0,by change 0 < W.startupModes+((2+3)+(2+(4*(W.blocks+2)+16)+3)); omega⟩,
    texActualR6StartupTerminalLocalMaterial W,next⟩

theorem texActualR6StartupTerminalPaidRowMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b)
    (next : Fin (q+texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b) :
    let D := texActualR6StartupBankMaterial W full allocatorStop oldA H B next
    texActualEpochStaticBankRowMaterial D D.terminal x y=⟨next,x,y,.stay,.stay⟩ := by
  intro D
  exact ite_eq_left rfl

theorem texActualR6StartupOtherLiteralRowMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b)
    (next : Fin (q+texActualR6CoreExtraMaterial W)) :
    let D := texActualR6StartupBankMaterial W full allocatorStop oldA H B next
    ∀ i : Fin D.size, i≠D.terminal → ∀ x y,
    let row := D.table i x y
    texActualEpochStaticBankRowMaterial D i x y =
      ⟨texActualEpochStaticBankModeMaterial D row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro D i h x y row
  exact ite_eq_right h

end TwoTapes.Physical.Preparation
