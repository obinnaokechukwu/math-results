module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.CharP.Two

/-! Exact binary scalar dichotomy, independent of the finite extension. -/

@[expose] public section
namespace DoubleCritical.PrivateCover

/-- The two scalars in the actual binary scalar field. -/
theorem binary_scalar_cases (r : ZMod 2) : r=0 ∨ r=1 := by
  let x : Fin 2 := r
  have hv : x.val=0 ∨ x.val=1 := by
    have h := x.isLt
    omega
  rcases hv with h0 | h1
  · exact Or.inl (show x=(0:Fin 2) from Fin.ext h0)
  · exact Or.inr (show x=(1:Fin 2) from Fin.ext h1)

end DoubleCritical.PrivateCover
