module
public import WindowTexActualEitherTerminalSpliceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualR6LaneSuffixCountMaterial (k : Nat) : Nat :=
  (50+(4+((6+(8+(k+2))+3)+8+4)))+66

/-- This is the actual R3 source's eleven physical component table
interface: each bank retains the same fixed A/B carrier and original
numeric state count. No clock, reached pose, or trace is input.
The true physical constructors for these fields are separate owners. -/
structure TexActualR6LaneSuffixComponentsMaterial (k a b : Nat) where
  reach : Table 4 a b
  reflect : Table 36 a b
  broadcast : Table 10 a b
  cleanup : Table 2 a b
  rewind : Table 2 a b
  sign : Table (6+(8+(k+2))+3) a b
  advance : Table 4 a b
  toStationary : Table 8 a b
  incoming : Table 24 a b
  clear : Table 6 a b
  stage : Table 28 a b

/-- Literal R3 sign-specific lane factory: same concrete component
order, transition modes and launch rows as the original exact source. -/
def texActualR6LaneSuffixTableMaterial {k a b : Nat}
    (C : TexActualR6LaneSuffixComponentsMaterial k a b) :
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
    (phaseSpliceTable (phaseSpliceTable C.clear C.stage (5:Fin 6) (0:Fin 28)) C.toStationary (33:Fin 34) (0:Fin 8))
    (23:Fin 24) (0:Fin 42)
  let frontMiddle:=phaseSpliceTable front middle (49:Fin 50) (⟨0,by omega⟩ : Fin (4+(n+8+4)))
  phaseSpliceTable frontMiddle tail (⟨50+(4+(n+8+4))-1,by omega⟩ : Fin (50+(4+(n+8+4))))
    (0:Fin 66)

def texActualR6OneLaneCountMaterial (k : Nat) : Nat :=
  13+texActualR6LaneSuffixCountMaterial k+texActualR6LaneSuffixCountMaterial k

/-- The original comparator author has 13 real states. Zero (8) and
positive (10) enter one fixed forward branch, negative (12) enters
the other fixed suffix. This is determined by the actual scanned word
and reached comparator mode, never ghost sign data. -/
def texActualR6SignedLaneTableMaterial {k a b : Nat}
    (order : Table 13 a b)
    (forward backward : TexActualR6LaneSuffixComponentsMaterial k a b) :
    Table (texActualR6OneLaneCountMaterial k) a b :=
  let n:=texActualR6LaneSuffixCountMaterial k
  let launch : Fin n := ⟨0,by dsimp [n,texActualR6LaneSuffixCountMaterial]; omega⟩
  let A:=texActualEitherTerminalSpliceMaterial order (texActualR6LaneSuffixTableMaterial forward)
    (8:Fin 13) (10:Fin 13) launch
  phaseSpliceTable A (texActualR6LaneSuffixTableMaterial backward) (⟨12,by omega⟩ : Fin (13+n)) launch

def texActualR6LaneForwardStopMaterial (k : Nat) : Fin (texActualR6OneLaneCountMaterial k) :=
  ⟨13+texActualR6LaneSuffixCountMaterial k-1,by
    unfold texActualR6OneLaneCountMaterial texActualR6LaneSuffixCountMaterial
    omega⟩

def texActualR6LaneNegativeStopMaterial (k : Nat) : Fin (texActualR6OneLaneCountMaterial k) :=
  ⟨texActualR6OneLaneCountMaterial k-1,by
    unfold texActualR6OneLaneCountMaterial texActualR6LaneSuffixCountMaterial
    omega⟩

def texActualR6LaneEntryMaterial (k : Nat) : Fin (texActualR6OneLaneCountMaterial k) :=
  ⟨0,by unfold texActualR6OneLaneCountMaterial texActualR6LaneSuffixCountMaterial; omega⟩

theorem texActualR6SignedLaneWidthsMaterial (k : Nat) :
    texActualR6LaneSuffixCountMaterial k=151+k ∧ texActualR6OneLaneCountMaterial k=315+2*k := by
  unfold texActualR6OneLaneCountMaterial texActualR6LaneSuffixCountMaterial
  omega

theorem texActualR6SignedLaneTerminalsDifferentMaterial (k : Nat) :
    texActualR6LaneForwardStopMaterial k≠texActualR6LaneNegativeStopMaterial k := by
  intro h
  have v:=congrArg Fin.val h
  change 13+texActualR6LaneSuffixCountMaterial k-1=texActualR6OneLaneCountMaterial k-1 at v
  unfold texActualR6OneLaneCountMaterial texActualR6LaneSuffixCountMaterial at v
  omega

end TwoTapes.Physical.Preparation
