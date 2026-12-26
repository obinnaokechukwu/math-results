module
public import WindowTexActualEitherTerminalSpliceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact ordinary old-source row of the actual native either-terminal
splice, using the same literal definition as its measured prefix.
Only the two paid producing source modes switch to the next bank. -/
theorem texActualEitherTerminalOldOtherRowMaterial {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (gate1 gate2 : Fin n) (launch : Fin m)
    (i : Fin n) (x : Fin a) (y : Fin b) (other1 : i≠gate1) (other2 : i≠gate2) :
    let row:=old i x y
    texActualEitherTerminalSpliceMaterial old next gate1 gate2 launch (phaseSpliceOldMode m i) x y=
      ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ :=by
  intro row
  have cap : (phaseSpliceOldMode m i).val<n:=i.isLt
  have idx : (⟨(phaseSpliceOldMode m i).val,cap⟩ : Fin n)=i:=Fin.ext rfl
  unfold texActualEitherTerminalSpliceMaterial
  rw [dite_eq_left cap]
  dsimp only
  rw [idx,ite_eq_right (fun h=>h.elim other1 other2)]

end TwoTapes.Physical.Preparation
