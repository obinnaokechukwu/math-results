module
public import WindowTexActualSelectedAllLaneDistinctHighFactoryMaterial
public import WindowTexActualEitherTerminalOldOtherRowMaterial
public import WindowTexActualR6StartupRightCornerLocalRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Ordinary comparator rows are literally the old selected order13
rows under the two fixed signed branches. At 8/10/12 the actual
literal table delegates the producing branch; this lemma never
asserts those rows ordinary. -/
theorem texActualDistinctHighSignedLaneComparatorOtherRowsMaterial {k a b : Nat}
    (order : Table 13 a b) (forward backward : TexActualR6LaneSuffixComponentsMaterial k a b) (back : Table 8 a b)
    (i : Fin 13) (other8 : i≠8) (other10 : i≠10) (other12 : i≠12) (x : Fin a) (y : Fin b) :
    let n:=texActualR6LaneSuffixCountMaterial k
    let mode:=fun i : Fin 13=>phaseSpliceOldMode n (phaseSpliceOldMode n i)
    let row:=order i x y
    texActualSelectedDistinctHighSignedLaneTableMaterial order forward backward back (mode i) x y=
      ⟨mode row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=by
  intro n mode row
  let F:=texActualSelectedDistinctHighLaneSuffixTableMaterial forward back
  let B:=texActualSelectedDistinctHighLaneSuffixTableMaterial backward back
  let launch : Fin n:=⟨0,by dsimp [n,texActualR6LaneSuffixCountMaterial]; omega⟩
  let A:=texActualEitherTerminalSpliceMaterial order F (8:Fin 13) (10:Fin 13) launch
  have no : phaseSpliceOldMode n i≠(⟨12,by omega⟩ : Fin (13+n)):=by
    intro eq
    have val:=congrArg (fun j : Fin (13+n)=>j.val) eq
    change i.val=12 at val
    exact other12 (Fin.ext val)
  have oldRow:=texActualEitherTerminalOldOtherRowMaterial order F (8:Fin 13) (10:Fin 13) launch i x y other8 other10
  have nextRow:=texActualPhaseSpliceOldOtherRowMaterial A B (⟨12,by omega⟩ : Fin (13+n)) launch
    (phaseSpliceOldMode n i) x y no
  change phaseSpliceTable A B (⟨12,by omega⟩ : Fin (13+n)) launch (mode i) x y=_
  change A (phaseSpliceOldMode n i) x y=⟨phaseSpliceOldMode n row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ at oldRow
  rw [oldRow] at nextRow
  exact nextRow

end TwoTapes.Physical.Preparation
