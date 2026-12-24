module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationDimensionPowerTaylor

public section
namespace TuranConvex

theorem compareShapeVariation_supportPowerFirstOrder
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H s F F₀ B α : ℝ,
      H=1+s*F → |F| ≤ B → |F-F₀| ≤ α → B * |s| ≤ 1 →
      |H^n-(1+(n:ℝ)*s*F₀)| ≤ (C*B^2 * |s|+(n:ℝ)*α) * |s| := by
  obtain ⟨M,hM,hT⟩ := compareShapeVariation_dimensionPowerTaylor n
  let A : ℝ := (n:ℝ)*((n:ℝ)-1)/2
  let C := M+|A|
  refine ⟨C,add_nonneg hM (abs_nonneg _),?_⟩
  intro H s F F₀ B α hH hF hclose hs
  let x := s*F
  have hxB : |x| ≤ B * |s| := by
    dsimp only [x]
    rw [abs_mul, mul_comm |s|]
    exact mul_le_mul_of_nonneg_right hF (abs_nonneg _)
  have hx : |x| ≤ 1 := hxB.trans hs
  have hT' : |(1+x)^n-(1+(n:ℝ)*x+A*x^2)| ≤ M * |x| ^3 := hT x hx
  have hcub : |x| ^3 ≤ |x| ^2 := by
    rw [pow_succ]
    calc
      _ ≤ |x| ^2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = _ := mul_one _
  have hlin : |(n:ℝ)*s*(F-F₀)| ≤ ((n:ℝ)*α) * |s| := by
    rw [abs_mul ((n:ℝ)*s), abs_mul (n:ℝ), abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      _ ≤ ((n:ℝ) * |s|)*α :=
        mul_le_mul_of_nonneg_left hclose (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))
      _ = _ := by ring
  have hQ : |A*x^2| = |A| * |x| ^2 := by rw [abs_mul, abs_pow]
  have hEq : H^n-(1+(n:ℝ)*s*F₀) =
      ((1+x)^n-(1+(n:ℝ)*x+A*x^2)) + A*x^2 + (n:ℝ)*s*(F-F₀) := by
    rw [hH]
    dsimp only [x]
    ring
  rw [hEq]
  calc
    _ ≤ |((1+x)^n-(1+(n:ℝ)*x+A*x^2)) + A*x^2| +
        |(n:ℝ)*s*(F-F₀)| := abs_add_le _ _
    _ ≤ (|((1+x)^n-(1+(n:ℝ)*x+A*x^2))| + |A*x^2|) +
        |(n:ℝ)*s*(F-F₀)| := add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ (M * |x| ^2 + |A| * |x| ^2) + ((n:ℝ)*α) * |s| := by
      rw [hQ]
      exact add_le_add (add_le_add (hT'.trans (mul_le_mul_of_nonneg_left hcub hM))
        (le_refl _)) hlin
    _ = C * |x| ^2 + ((n:ℝ)*α) * |s| := by dsimp only [C]; ring
    _ ≤ C*(B * |s|)^2 + ((n:ℝ)*α) * |s| :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxB _)
        (add_nonneg hM (abs_nonneg _))) (le_refl _)
    _ = _ := by ring

end TuranConvex
