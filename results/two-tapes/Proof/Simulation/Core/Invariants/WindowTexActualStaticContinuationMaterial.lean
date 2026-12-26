module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal ordinary fixed-table continuation. Every old row is retained on
the original finite mode block; every new row is the addressed finite future.
No execution, callback trace, state-dependent table size, or time is input. -/
def texActualStaticContinuationMaterial {q extra a b : Nat}
    (old : Table q a b)
    (future : Fin extra → Fin a → Fin b → Instruction (q+extra) a b) :
    Table (q+extra) a b :=
  fun z x y =>
    if h : z.val < q then
      let row := old ⟨z.val,h⟩ x y
      ⟨phaseSpliceOldMode extra row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else
      future ⟨z.val-q,by have fit := z.isLt; omega⟩ x y

theorem texActualStaticContinuationOldRowMaterial {q extra a b : Nat}
    (old : Table q a b)
    (future : Fin extra → Fin a → Fin b → Instruction (q+extra) a b)
    (i : Fin q) (x : Fin a) (y : Fin b) :
    let row := old i x y
    texActualStaticContinuationMaterial old future (phaseSpliceOldMode extra i) x y =
      ⟨phaseSpliceOldMode extra row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  have inside : (phaseSpliceOldMode extra i).val < q := i.isLt
  have index : (⟨(phaseSpliceOldMode extra i).val,inside⟩ : Fin q) = i := Fin.ext rfl
  unfold texActualStaticContinuationMaterial
  rw [dite_eq_left inside]
  rw [index]

theorem texActualStaticContinuationNewRowMaterial {q extra a b : Nat}
    (old : Table q a b)
    (future : Fin extra → Fin a → Fin b → Instruction (q+extra) a b)
    (i : Fin extra) (x : Fin a) (y : Fin b) :
    texActualStaticContinuationMaterial old future (phaseSpliceNewMode q i) x y =
      future i x y := by
  have outside : ¬ (phaseSpliceNewMode q i).val < q := by
    change ¬ (q+i.val < q)
    omega
  have index (bound : (phaseSpliceNewMode q i).val-q < extra) :
      (⟨(phaseSpliceNewMode q i).val-q,bound⟩ : Fin extra) = i := by
    apply Fin.ext
    change q+i.val-q=i.val
    omega
  unfold texActualStaticContinuationMaterial
  rw [dite_eq_right outside]
  rw [index]

end TwoTapes.Physical.Preparation
