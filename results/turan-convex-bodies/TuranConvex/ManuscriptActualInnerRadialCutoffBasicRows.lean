module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- The actual cutoff has the literal three analytic facts required
for the bulk integral. They follow from the existing Mathlib
smooth transition, without any measure or derivative-mass proof. -/
public theorem manuscript_actual_inner_radial_cutoff_basic_rows
    (ε : ℝ) (hε : 0 < ε) :
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    Continuous C ∧ (∀ r : ℝ, r ≤ 1-ε → C r=1) ∧
      (∀ r : ℝ, 0 ≤ C r ∧ C r ≤ 1) := by
  intro C
  refine ⟨Real.smoothTransition.continuous.comp
    ((continuous_const.sub continuous_id).div_const ε), ?_, ?_⟩
  · intro r hr
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith only [hr]))
  · intro r
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

end TuranConvex
