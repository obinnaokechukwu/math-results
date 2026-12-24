module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology

namespace TuranConvex

@[expose] public noncomputable def manuscript_pws_scales (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

public theorem manuscript_pws_scales_pos_le_one (n : ℕ) :
    0 < manuscript_pws_scales n ∧ manuscript_pws_scales n ≤ 1 := by
  unfold manuscript_pws_scales
  have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hl : 1 ≤ (n : ℝ) + 1 := by linarith
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hl), (div_le_one (zero_lt_one.trans_le hl)).2 hl⟩

public theorem manuscript_pws_scales_tendsto :
    Tendsto manuscript_pws_scales atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

public theorem manuscript_pws_strict_margin_eventually (a : ℝ) (ha : 1 < a) :
    ∀ᶠ n in atTop, ∀ w : ℝ, a < w → 0 < w - 1 - 4 * manuscript_pws_scales n := by
  have h : (0 : ℝ) < (a - 1) / 4 := by linarith
  have H := (tendsto_order.1 manuscript_pws_scales_tendsto).2 ((a - 1) / 4) h
  filter_upwards [H] with n hn w hw
  linarith

end TuranConvex
