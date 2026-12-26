module
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Every physical B cell outside the actual measured head
lease is unchanged at every paid configuration. This follows
from the literal machine step's only B write, not an asserted
outer frame equality. -/
theorem texActualRootMeasuredBExteriorMaterial {n a b : Nat} (T : Table n a b)
    (c : Configuration n a b) (paid : Nat) (stop : Fin n) (ownsA ownsB : Int→Prop)
    (cut : TexEpochMeasuredBankCut T c paid stop ownsA ownsB) :
    ∀ t≤paid,∀ z,¬ownsB z→(run T c t).tapeB z=c.tapeB z :=by
  intro t
  induction t with
  | zero =>
    intro ht z outside
    rfl
  | succ t ih =>
    intro ht z outside
    let x:=run T c t
    have own : ownsB x.headB:=(cut.visited t (by omega)).2
    have ne : z≠x.headB:=by
      intro eq
      exact outside (eq.symm ▸ own)
    change (step T x).tapeB z=c.tapeB z
    unfold step
    dsimp only
    rw [overwrite,ite_eq_right ne]
    exact ih (by omega) z outside

end TwoTapes.Physical.Preparation
