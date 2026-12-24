module
public import TuranConvex.ManuscriptScalarCompactDensityRealJetBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_radius_four_weighted_residual_jet_from_proof_operands
    (R : ℝ → ℂ) (A W δ : ℝ) (d : ℕ)
    (hA : 0 ≤ A)
    (hDensity : ∃ r : ℝ → ℂ, Integrable r ∧ Function.support r ⊆ Icc (-4) 4 ∧
      (∫ x : ℝ, ‖r x‖) ≤ A * (∫ t : ℝ, ‖R t‖) ∧
      (∀ t : ℝ, R t = manuscript_scalar_negative_fourier r t))
    (hTail : (∫ t : ℝ, ‖R t‖) ≤ (2/δ^d)*W) :
    ∀ n, ‖iteratedDeriv n R 0‖ ≤ 4^n * (A * ((2/δ^d)*W)) := by
  obtain ⟨r,hr,hrS,hrBound,hR⟩ := hDensity
  have hEq : R = manuscript_scalar_negative_fourier r := funext hR
  intro n
  rw [hEq]
  apply (manuscript_scalar_compact_density_real_jet_bound r 4 (by norm_num) hr hrS n).trans
  exact mul_le_mul_of_nonneg_left
    (hrBound.trans (mul_le_mul_of_nonneg_left hTail hA)) (pow_nonneg (by norm_num) _)

end TuranConvex
