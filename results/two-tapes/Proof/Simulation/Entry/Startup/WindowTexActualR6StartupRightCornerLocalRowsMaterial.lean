module
public import WindowTexActualR6StartupSentinelAddressesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact old nonproducer row of the literal native phase splice.
This is the original local formula used by the historical
canonical A-home row proof, with the current actual table type. -/
theorem texActualPhaseSpliceOldOtherRowMaterial {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (i : Fin n) (x : Fin a) (y : Fin b) (other : i≠gate) :
    let row:=T i x y
    phaseSpliceTable T U gate launch (phaseSpliceOldMode m i) x y=
      ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  have lo : (phaseSpliceOldMode m i).val<n := i.isLt
  have index : (⟨(phaseSpliceOldMode m i).val,lo⟩ : Fin n)=i := Fin.ext rfl
  unfold phaseSpliceTable
  rw [dite_eq_left lo]
  dsimp only
  rw [index,ite_eq_right other]

/-- The actual old producer pays the first new row, without an
additional transition. -/
theorem texActualPhaseSpliceHandoffRowMaterial {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (x : Fin a) (y : Fin b) :
    let row:=U launch x y
    phaseSpliceTable T U gate launch (phaseSpliceOldMode m gate) x y=
      ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  have lo : (phaseSpliceOldMode m gate).val<n := gate.isLt
  have index : (⟨(phaseSpliceOldMode m gate).val,lo⟩ : Fin n)=gate := Fin.ext rfl
  unfold phaseSpliceTable
  rw [dite_eq_left lo]
  dsimp only
  rw [index,ite_eq_left rfl]

theorem texActualPhaseSpliceNewRowMaterial {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (i : Fin m) (x : Fin a) (y : Fin b) :
    let row:=U i x y
    phaseSpliceTable T U gate launch (phaseSpliceNewMode n i) x y=
      ⟨phaseSpliceNewMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro row
  have outside : ¬(phaseSpliceNewMode n i).val<n := by change ¬n+i.val<n; omega
  unfold phaseSpliceTable
  rw [dite_eq_right outside]
  have eq : (⟨(phaseSpliceNewMode n i).val-n,by
    have h:=i.isLt
    change n+i.val-n<m
    omega⟩ : Fin m)=i := by
    apply Fin.ext
    change n+i.val-n=i.val
    omega
  rw [eq]

/-- Exact current right-corner local modes inside V. No absolute
old mode-number assumption: the literal H table sits after the
2 A-home modes and before the B suffix, then V adds the actual
full startup width. -/
def texActualR6StartupRightCornerLocalModeMaterial (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 3) : Fin (texActualR6CoreRangeWidthMaterial W 0) :=
  phaseSpliceNewMode W.startupModes
    (phaseSpliceOldMode (2+(4*(W.blocks+2)+16)+3) (phaseSpliceNewMode 2 i))

theorem texActualR6StartupRightCornerLocalModeValMaterial (W : TexActualR6CoreWidthsMaterial) (i : Fin 3) :
    (texActualR6StartupRightCornerLocalModeMaterial W i).val=W.startupModes+2+i.val := by
  change W.startupModes+(2+i.val)=W.startupModes+2+i.val
  omega

/-- The actual preserved home-done control pays H0 itself, and
each genuine H row before its terminal is lifted into V. Both
rows follow literal phaseSplice definitions; no mounted-row
hypotheses or additional handoff tick. -/
theorem texActualR6StartupVRightCornerRowsMaterial {a b : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b) :
    let V:=texActualR6StartupVMaterial W full allocatorStop oldA H B
    let mode:=texActualR6StartupRightCornerLocalModeMaterial W
    (∀ x y,let row:=H 0 x y
      V (texActualR6StartupSentinelHomeLocalMaterial W 1) x y=
        ⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ i : Fin 3,i≠2→∀ x y,let row:=H i x y
      V (mode i) x y=⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro V mode
  let width:=2+(4*(W.blocks+2)+16)+3
  let J:=phaseSpliceTable oldA H (1:Fin 2) (0:Fin 3)
  let homes:=phaseSpliceTable J B (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin width)
  constructor
  · intro x y row
    have hJ:=texActualPhaseSpliceHandoffRowMaterial oldA H (1:Fin 2) (0:Fin 3) x y
    have hHome:=texActualPhaseSpliceOldOtherRowMaterial J B (phaseSpliceNewMode 2 (2:Fin 3))
      (0:Fin width) (phaseSpliceOldMode 3 (1:Fin 2)) x y (by decide)
    have hV:=texActualPhaseSpliceNewRowMaterial full homes allocatorStop 0
      (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y
    change V (texActualR6StartupSentinelHomeLocalMaterial W 1) x y=
      ⟨phaseSpliceNewMode W.startupModes (homes (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y).state,
        (homes (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y).writeA,
        (homes (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y).writeB,
        (homes (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y).moveA,
        (homes (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y).moveB⟩ at hV
    change homes (phaseSpliceOldMode width (phaseSpliceOldMode 3 (1:Fin 2))) x y=
      ⟨phaseSpliceOldMode width (J (phaseSpliceOldMode 3 (1:Fin 2)) x y).state,
        (J (phaseSpliceOldMode 3 (1:Fin 2)) x y).writeA,(J (phaseSpliceOldMode 3 (1:Fin 2)) x y).writeB,
        (J (phaseSpliceOldMode 3 (1:Fin 2)) x y).moveA,(J (phaseSpliceOldMode 3 (1:Fin 2)) x y).moveB⟩ at hHome
    change J (phaseSpliceOldMode 3 (1:Fin 2)) x y=⟨phaseSpliceNewMode 2 row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ at hJ
    rw [hJ] at hHome
    rw [hHome] at hV
    exact hV
  · intro i other x y row
    have away : phaseSpliceNewMode 2 i≠phaseSpliceNewMode 2 (2:Fin 3) := by
      intro eq
      have v:=congrArg (fun z : Fin (2+3)=>z.val) eq
      exact other (Fin.ext (Nat.add_left_cancel v))
    have hJ:=texActualPhaseSpliceNewRowMaterial oldA H (1:Fin 2) (0:Fin 3) i x y
    have hHome:=texActualPhaseSpliceOldOtherRowMaterial J B (phaseSpliceNewMode 2 (2:Fin 3))
      (0:Fin width) (phaseSpliceNewMode 2 i) x y away
    have hV:=texActualPhaseSpliceNewRowMaterial full homes allocatorStop 0
      (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y
    change V (mode i) x y=
      ⟨phaseSpliceNewMode W.startupModes (homes (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y).state,
        (homes (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y).writeA,
        (homes (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y).writeB,
        (homes (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y).moveA,
        (homes (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y).moveB⟩ at hV
    change homes (phaseSpliceOldMode width (phaseSpliceNewMode 2 i)) x y=
      ⟨phaseSpliceOldMode width (J (phaseSpliceNewMode 2 i) x y).state,
        (J (phaseSpliceNewMode 2 i) x y).writeA,(J (phaseSpliceNewMode 2 i) x y).writeB,
        (J (phaseSpliceNewMode 2 i) x y).moveA,(J (phaseSpliceNewMode 2 i) x y).moveB⟩ at hHome
    change J (phaseSpliceNewMode 2 i) x y=⟨phaseSpliceNewMode 2 row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ at hJ
    rw [hJ] at hHome
    rw [hHome] at hV
    exact hV

end TwoTapes.Physical.Preparation
