module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- Pointwise before averaging: the residual on the right uses only the
factor-independent quantities q, p, Γ, z, ε. -/
public theorem manuscript_factor_free_directional_comparison_absorption
    (q p Γ ν z ε C τ κ D : ℝ)
    (hν : 0 ≤ ν) (hκε : 0 ≤ κ*ε)
    (hτ : C*τ ≤ (1:ℝ)/8) (hSmall : κ*ε*D ≤ (1:ℝ)/8)
    (hΓ : Γ ≤ D * (Real.sqrt ν + ν))
    (hLine : 2*p + (1-C*τ)*ν - 2*z*Real.sqrt ν ≤ q) :
    ν/4 ≤ q - 2*p - κ*ε*Γ + 4*z^2 + (κ*ε*D)^2 := by
  let a := κ*ε*D
  let s := Real.sqrt ν
  have hs : s^2 = ν := Real.sq_sqrt hν
  have hG : κ*ε*Γ ≤ a*s + a*ν := by
    have H := mul_le_mul_of_nonneg_left hΓ hκε
    change κ*ε*Γ ≤ (κ*ε*D)*Real.sqrt ν + (κ*ε*D)*ν
    nlinarith only [H]
  have hB₁ : C*τ*ν ≤ ((1:ℝ)/8)*ν :=
    mul_le_mul_of_nonneg_right hτ hν
  have hB₂ : a*ν ≤ ((1:ℝ)/8)*ν :=
    mul_le_mul_of_nonneg_right hSmall hν
  have hE₁ : 2*z*s ≤ ν/4 + 4*z^2 := by
    nlinarith only [sq_nonneg (s/2 - 2*z), hs]
  have hE₂ : a*s ≤ ν/4 + a^2 := by
    nlinarith only [sq_nonneg (s/2 - a), hs]
  change 2*p + (1-C*τ)*ν - 2*z*s ≤ q at hLine
  change ν/4 ≤ q - 2*p - κ*ε*Γ + 4*z^2 + a^2
  nlinarith only [hLine,hG,hB₁,hB₂,hE₁,hE₂]

end TuranConvex
