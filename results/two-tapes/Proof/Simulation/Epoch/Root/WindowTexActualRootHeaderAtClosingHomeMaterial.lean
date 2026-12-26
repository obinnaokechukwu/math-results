module
public import WindowTexActualRootSelectedUnaryHeaderGrowthMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual retained header does not move or get copied by
closing. Re-index its same physical addresses by the fixed
D0 home used for the next exponent-growing bank. -/
theorem texActualRootHeaderAtClosingHomeMaterial {b : Nat}
    (token first last : Fin b→Bool) (before after : Int→Fin b)
    (Bp D0 : Int) (s : Nat) (home : D0=Bp+Int.ofNat s)
    (held : after=before)
    (chart : ∀ i<s,let w:=before (Bp+Int.ofNat i);token w=true ∧ first w=decide (i=0) ∧ last w=decide (i+1=s)) :
    ∀ i,0<i → i≤s → let w:=after (D0-Int.ofNat i);token w=true ∧ first w=decide (i=s) ∧ last w=decide (i=1) :=by
  intro i positive bound
  let j:=s-i
  have jLess : j<s:=by dsimp [j]; omega
  have cast : Int.ofNat j=Int.ofNat s-Int.ofNat i:=Int.ofNat_sub bound
  have addr : D0-Int.ofNat i=Bp+Int.ofNat j:=by rw [home,cast]; omega
  rw [held,addr]
  have h:=chart j jLess
  have firstEq : decide (j=0)=decide (i=s):=decide_eq_decide.mpr (by dsimp [j]; omega)
  have lastEq : decide (j+1=s)=decide (i=1):=decide_eq_decide.mpr (by dsimp [j]; omega)
  exact ⟨h.1,h.2.1.trans firstEq,h.2.2.trans lastEq⟩

end TwoTapes.Physical.Preparation
