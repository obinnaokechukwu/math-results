module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace TuranConvex

theorem compareShapeVariation_chartGradientPairingBound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ z gx gθ : E) (r c Δ M : ℝ)
    (hθ : ‖θ‖ = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : (1:ℝ)/2 ≤ c)
    (hΔ : ‖gx-gθ‖ ≤ Δ) (hM : ‖gx‖ ≤ M) :
    |inner ℝ gx (z - (r*‖z‖^2/c) • θ) - inner ℝ gθ z| ≤
      (Δ + 2*M*‖z‖) * ‖z‖ := by
  let k := r*‖z‖^2/c
  have hc0 : 0 < c := by linarith
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg hr0 (sq_nonneg _)) hc0.le
  have hk : k ≤ 2*‖z‖^2 := by
    change r*‖z‖^2/c ≤ 2*‖z‖^2
    apply (div_le_iff₀ hc0).2
    calc
      r*‖z‖^2 ≤ 1*‖z‖^2 := mul_le_mul_of_nonneg_right hr1 (sq_nonneg _)
      _ ≤ (2*‖z‖^2)*c := by
        have hh : (1:ℝ) ≤ 2*c := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖z‖)]
  have ha : |inner ℝ (gx-gθ) z| ≤ Δ*‖z‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _))
  have hb : |inner ℝ gx θ| ≤ M := by
    simpa only [hθ, mul_one] using (abs_real_inner_le_norm gx θ).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg θ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  change |inner ℝ gx (z - k • θ) - inner ℝ gθ z| ≤ _
  have hsplit : inner ℝ gx (z - k • θ) - inner ℝ gθ z =
      inner ℝ (gx-gθ) z + -(k * inner ℝ gx θ) := by
    rw [inner_sub_right, real_inner_smul_right, inner_sub_left]
    ring
  rw [hsplit]
  calc
    _ ≤ |inner ℝ (gx-gθ) z| + |-(k*inner ℝ gx θ)| := abs_add_le _ _
    _ = |inner ℝ (gx-gθ) z| + k*|inner ℝ gx θ| := by
      rw [abs_neg, abs_mul, abs_of_nonneg hk0]
    _ ≤ Δ*‖z‖ + (2*‖z‖^2)*M :=
      add_le_add ha (mul_le_mul hk hb (abs_nonneg _) (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (sq_nonneg _)))
    _ = _ := by ring

end TuranConvex
