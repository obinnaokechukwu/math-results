module
public import WindowTexActualInitialLaneR3LiteralFactoryMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact original lane order and counts, with the new actual
same-width stationary-high author only on the early to-D bank.
The later back8 remains the original read-only table. This is a
distinct literal replacement for the old factory, not old P identity. -/
def texActualSelectedDistinctHighLaneSuffixTableMaterial {k a b : Nat}
    (C : TexActualR6LaneSuffixComponentsMaterial k a b) (back : Table 8 a b) :
    Table (texActualR6LaneSuffixCountMaterial k) a b :=
  let front:=phaseSpliceTable C.reach (phaseSpliceTable C.reflect C.broadcast (35:Fin 36) (0:Fin 10))
    (3:Fin 4) (0:Fin 46)
  let cleanupA1:=phaseSpliceTable C.cleanup C.rewind (1:Fin 2) (0:Fin 2)
  let n:=6+(8+(k+2))+3
  let signReturn:=phaseSpliceTable
    (phaseSpliceTable C.sign C.toStationary (⟨n-1,by dsimp [n]; omega⟩ : Fin n) (0:Fin 8))
    C.advance (⟨n+8-1,by omega⟩ : Fin (n+8)) (0:Fin 4)
  let middle:=phaseSpliceTable cleanupA1 signReturn (3:Fin 4) (⟨0,by omega⟩ : Fin (n+8+4))
  let tail:=phaseSpliceTable C.incoming
    (phaseSpliceTable (phaseSpliceTable C.clear C.stage (5:Fin 6) (0:Fin 28)) back (33:Fin 34) (0:Fin 8))
    (23:Fin 24) (0:Fin 42)
  let frontMiddle:=phaseSpliceTable front middle (49:Fin 50) (⟨0,by omega⟩ : Fin (4+(n+8+4)))
  phaseSpliceTable frontMiddle tail (⟨50+(4+(n+8+4))-1,by omega⟩ : Fin (50+(4+(n+8+4))))
    (0:Fin 66)

/-- Both fixed signed branches have the chosen early author and
separate unchanged final back. The real comparator output chooses
the branch exactly as in the original fixed lane. -/
def texActualSelectedDistinctHighSignedLaneTableMaterial {k a b : Nat}
    (order : Table 13 a b)
    (forward backward : TexActualR6LaneSuffixComponentsMaterial k a b) (back : Table 8 a b) :
    Table (texActualR6OneLaneCountMaterial k) a b :=
  let n:=texActualR6LaneSuffixCountMaterial k
  let launch : Fin n := ⟨0,by dsimp [n,texActualR6LaneSuffixCountMaterial]; omega⟩
  let A:=texActualEitherTerminalSpliceMaterial order (texActualSelectedDistinctHighLaneSuffixTableMaterial forward back)
    (8:Fin 13) (10:Fin 13) launch
  phaseSpliceTable A (texActualSelectedDistinctHighLaneSuffixTableMaterial backward back) (⟨12,by omega⟩ : Fin (13+n)) launch

/-- Literal finite prefix of all k logical lanes, following the
authentic all-lane controller's two real terminal rows. The final
10-state moving launch is deliberately left outside this prefix
until its actual selected physical rows are supplied. -/
def texActualSelectedDistinctHighAllLanePrefixTableMaterial {k a b : Nat}
    (hk : 0<k)
    (order : Fin k→Table 13 a b)
    (forward backward : Fin k→TexActualR6LaneSuffixComponentsMaterial k a b)
    (back : Table 8 a b) :
    Table (texActualR6OneLaneCountMaterial k*(k-1+1)) a b :=
  let banks:=fun j=>texActualSelectedDistinctHighSignedLaneTableMaterial (order j) (forward j) (backward j) back
  texActualFixedLanePrefixTableMaterial banks
    (texActualR6LaneForwardStopMaterial k) (texActualR6LaneNegativeStopMaterial k)
    (texActualR6LaneEntryMaterial k) (k-1) (by omega)

theorem texActualSelectedDistinctHighAllLanePrefixWidthMaterial (k : Nat) (hk : 0<k) :
    texActualR6OneLaneCountMaterial k*(k-1+1)+10=k*(315+2*k)+10 := by
  rw [show k-1+1=k by omega,(texActualR6SignedLaneWidthsMaterial k).2,Nat.mul_comm (315+2*k) k]

end TwoTapes.Physical.Preparation
