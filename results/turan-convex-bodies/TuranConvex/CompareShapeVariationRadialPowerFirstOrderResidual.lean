module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

public section
namespace TuranConvex

/-- Quantitative removal of the true quadratic support and gradient terms
from the original arbitrary-power radial comparator. -/
theorem compareShapeVariation_radialPowerFirstOrderResidual
    (n : ℕ) (r s f f₀ g B M α : ℝ)
    (hf : |f| ≤ B) (hg0 : 0 ≤ g) (hg : g ≤ M)
    (hclose : |f-f₀| ≤ α)
    (herr : |r - (1+(n:ℝ)*(s*f) + ((n:ℝ)*((n:ℝ)-1)/2)*(s*f)^2 -
      (n:ℝ)*(|s| * g)^2/2)| ≤ s^2) :
    |r - (1+(n:ℝ)*(s*f₀))| ≤
      (1+|((n:ℝ)*((n:ℝ)-1)/2)| * B^2+(n:ℝ)/2*M^2) * |s|^2 +
      ((n:ℝ)*α) * |s| := by
  let d : ℝ := n
  let A : ℝ := d*(d-1)/2
  let τ := |s|
  let e := r-(1+d*(s*f)+A*(s*f)^2-d*(τ*g)^2/2)
  have hτ : 0 ≤ τ := abs_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hd2 : 0 ≤ d/2 := div_nonneg hd (zero_le_two : (0:ℝ) ≤ 2)
  have he : |e| ≤ τ^2 := by
    change |e| ≤ |s|^2
    rw [sq_abs]
    exact herr
  have hu : |s*f| ≤ τ*B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf hτ
  have hv : τ*g ≤ τ*M := mul_le_mul_of_nonneg_left hg hτ
  have hQ : |A*(s*f)^2| ≤ (|A| * B^2)*τ^2 := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ |A| * (τ*B)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
      _ = _ := by ring
  have hG : |d/2*(τ*g)^2| ≤ (d/2*M^2)*τ^2 := by
    rw [abs_of_nonneg (mul_nonneg hd2 (sq_nonneg _))]
    calc
      _ ≤ d/2*(τ*M)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hτ hg0) hv _) hd2
      _ = _ := by ring
  have hF : |d*s*(f-f₀)| ≤ (d*α)*τ := by
    rw [abs_mul (d*s),abs_mul d,abs_of_nonneg hd]
    change d*τ * |f-f₀| ≤ _
    calc
      _ ≤ (d*τ)*α := mul_le_mul_of_nonneg_left hclose (mul_nonneg hd hτ)
      _ = _ := by ring
  have heq : r-(1+d*(s*f₀)) = e+A*(s*f)^2-d/2*(τ*g)^2+d*s*(f-f₀) := by
    dsimp only [e]
    ring
  have habs (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)
  change |r - (1+d*(s*f₀))| ≤ (1+|A| * B^2+d/2*M^2)*τ^2 + (d*α)*τ
  rw [heq]
  calc
    _ ≤ |e+A*(s*f)^2-d/2*(τ*g)^2| + |d*s*(f-f₀)| := abs_add_le _ _
    _ ≤ (|e+A*(s*f)^2|+|d/2*(τ*g)^2|) + |d*s*(f-f₀)| :=
      add_le_add (habs _ _) (le_refl _)
    _ ≤ ((|e|+|A*(s*f)^2|)+|d/2*(τ*g)^2|) + |d*s*(f-f₀)| :=
      add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
    _ ≤ ((τ^2+(|A| * B^2)*τ^2)+(d/2*M^2)*τ^2) + (d*α)*τ :=
      add_le_add (add_le_add (add_le_add he hQ) hG) hF
    _ = _ := by ring

end TuranConvex
