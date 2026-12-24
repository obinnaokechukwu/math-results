module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationDimensionPowerTaylor

public section
namespace TuranConvex

theorem compareShapeVariation_actualRadialPowerExpansion (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ x u gSq e τ X B D η : ℝ, 0 ≤ τ → 0 ≤ X → 0 ≤ B → 0 ≤ D →
      |x| ≤ 1 → |x| ≤ X*τ → |u| ≤ B*τ → |x-u| ≤ D*τ^2 →
      x = u - gSq/2 + e → |e| ≤ η*τ^2 →
      |(1+x)^d - (1+(d:ℝ)*u+((d:ℝ)*((d:ℝ)-1)/2)*u^2-(d:ℝ)*gSq/2)| ≤
        (d:ℝ)*η*τ^2 +
          (C*X^3 + |((d:ℝ)*((d:ℝ)-1)/2)| * D*(X+B))*τ^3 := by
  obtain ⟨C,hC,hall⟩ := compareShapeVariation_dimensionPowerTaylor d
  refine ⟨C,hC,?_⟩
  intro x u gSq e τ X B D η hτ hX hB hD hx1 hx hu hdiff heq he
  let A : ℝ := (d:ℝ)*((d:ℝ)-1)/2
  let T : ℝ := (1+x)^d - (1+(d:ℝ)*x+A*x^2)
  have hT : |T| ≤ C * |x| ^ 3 := hall x hx1
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have hxCube : |x| ^ 3 ≤ X^3*τ^3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hsum : |x+u| ≤ (X+B)*τ := by
    calc
      _ ≤ |x| + |u| := abs_add_le _ _
      _ ≤ X*τ+B*τ := add_le_add hx hu
      _ = _ := by ring
  have hcross : |(x-u)*(x+u)| ≤ (D*τ^2)*((X+B)*τ) := by
    rw [abs_mul]
    exact mul_le_mul hdiff hsum (abs_nonneg _) (mul_nonneg hD (sq_nonneg _))
  have hR : (1+x)^d - (1+(d:ℝ)*u+A*u^2-(d:ℝ)*gSq/2) =
      T + (d:ℝ)*e + A*((x-u)*(x+u)) := by
    have hlin : (d:ℝ)*x = (d:ℝ)*u-(d:ℝ)*gSq/2+(d:ℝ)*e := by
      rw [heq]
      ring
    calc
      _ = T + ((d:ℝ)*x-(d:ℝ)*u+(d:ℝ)*gSq/2) + A*((x-u)*(x+u)) := by
        dsimp only [T]
        ring
      _ = _ := by rw [hlin]; ring
  change |(1+x)^d - (1+(d:ℝ)*u+A*u^2-(d:ℝ)*gSq/2)| ≤
    (d:ℝ)*η*τ^2+(C*X^3+ |A| * D*(X+B))*τ^3
  rw [hR]
  calc
    _ ≤ |T| + |(d:ℝ)*e| + |A*((x-u)*(x+u))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ C*(X^3*τ^3)+(d:ℝ)*(η*τ^2)+ |A| * ((D*τ^2)*((X+B)*τ)) := by
      rw [abs_mul, abs_of_nonneg hd, abs_mul]
      exact add_le_add
        (add_le_add (hT.trans (mul_le_mul_of_nonneg_left hxCube hC))
          (mul_le_mul_of_nonneg_left he hd))
        (mul_le_mul_of_nonneg_left hcross (abs_nonneg _))
    _ = _ := by ring

end TuranConvex
