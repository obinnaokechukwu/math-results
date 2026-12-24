module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace TuranConvex

theorem compareShapeVariation_dimensionPowerTaylor (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 →
      |(1+x)^d - (1+(d:ℝ)*x+((d:ℝ)*((d:ℝ)-1)/2)*x^2)| ≤ C * |x| ^ 3 := by
  induction d with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro x _
    norm_num
  | succ d ih =>
    obtain ⟨C,hC,hCAll⟩ := ih
    let A : ℝ := (d:ℝ)*((d:ℝ)-1)/2
    refine ⟨2*C+|A|,add_nonneg (mul_nonneg (by norm_num) hC) (abs_nonneg _),?_⟩
    intro x hx
    let R := (1+x)^d - (1+(d:ℝ)*x+A*x^2)
    have hR : |R| ≤ C * |x| ^ 3 := hCAll x hx
    have hpos : 0 ≤ 1+x := by linarith only [(abs_le.mp hx).1]
    have htop : |1+x| ≤ 2 := by
      rw [abs_of_nonneg hpos]
      linarith only [(abs_le.mp hx).2]
    have hrec : (1+x)^(d+1) -
        (1+((d+1:ℕ):ℝ)*x+(((d+1:ℕ):ℝ)*(((d+1:ℕ):ℝ)-1)/2)*x^2) =
        (1+x)*R + A*x^3 := by
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      dsimp only [R,A]
      ring
    rw [hrec]
    calc
      _ ≤ |(1+x)*R| + |A*x^3| := abs_add_le _ _
      _ = |1+x| * |R| + |A| * |x| ^ 3 := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 2*(C * |x| ^ 3)+|A| * |x| ^ 3 :=
        add_le_add (mul_le_mul htop hR (abs_nonneg _) (by norm_num)) (le_refl _)
      _ = _ := by ring

end TuranConvex
