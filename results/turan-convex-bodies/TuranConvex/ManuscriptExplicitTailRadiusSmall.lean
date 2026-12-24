module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace TuranConvex

public theorem manuscript_explicit_tail_radius_small (B : ℝ) (hB : 0 ≤ B) :
    let δ := 1 / (4 * (B+1))
    0 < δ ∧ 2 * δ * B ≤ 1/2 := by
  intro δ
  have hDen : 0 < 4*(B+1) := by linarith
  have hδ : 0 < δ := one_div_pos.mpr hDen
  have hExact : δ * (4*(B+1)) = 1 := div_mul_cancel₀ _ hDen.ne'
  exact ⟨hδ, by nlinarith only [hExact,hδ.le]⟩

end TuranConvex
