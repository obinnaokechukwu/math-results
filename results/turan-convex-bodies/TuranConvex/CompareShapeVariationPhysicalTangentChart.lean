module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace TuranConvex

/-- The actual tangent coordinate of the chosen positive-cosine
normal, with its exact reconstruction and inherited chord bound. -/
theorem compareShapeVariation_positiveNormal_tangentChart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ ω : E) (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1)
    (hCos : 0 < inner ℝ θ ω) :
    let c := inner ℝ θ ω
    let z := ω - c • θ
    inner ℝ θ z = 0 ∧ ‖z‖ ≤ ‖θ - ω‖ ∧ ‖z‖^2 < 1 ∧
      Real.sqrt (1 - ‖z‖^2) = c ∧
      ω = z + Real.sqrt (1 - ‖z‖^2) • θ := by
  let c := inner ℝ θ ω
  let z := ω - c • θ
  change 0 < c at hCos
  change inner ℝ θ z = 0 ∧ ‖z‖ ≤ ‖θ - ω‖ ∧ ‖z‖^2 < 1 ∧
    Real.sqrt (1 - ‖z‖^2) = c ∧ ω = z + Real.sqrt (1 - ‖z‖^2) • θ
  have hθθ : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hzOrth : inner ℝ θ z = 0 := by
    change inner ℝ θ (ω - c • θ) = 0
    rw [inner_sub_right, real_inner_smul_right, hθθ, mul_one]
    exact sub_self c
  have hcSym : inner ℝ ω θ = c := real_inner_comm θ ω
  have hzSq : ‖z‖^2 = 1 - c^2 := by
    change ‖ω - c • θ‖^2 = 1 - c^2
    rw [norm_sub_sq_real, hω, real_inner_smul_right, hcSym, norm_smul,
      Real.norm_eq_abs, abs_of_pos hCos, hθ, mul_one]
    ring
  have hzLt : ‖z‖^2 < 1 := by
    rw [hzSq]
    exact sub_lt_self _ (pow_pos hCos 2)
  have hDist : ‖z‖ ≤ ‖θ-ω‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hzSq, norm_sub_sq_real, hθ, hω]
    change 1-c^2 ≤ 1^2 - 2*c + 1^2
    nlinarith only [sq_nonneg (1-c)]
  have hSqrt : Real.sqrt (1 - ‖z‖^2) = c := by
    rw [hzSq, show (1 : ℝ) - (1 - c^2) = c^2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_pos hCos]
  refine ⟨hzOrth, hDist, hzLt, hSqrt, ?_⟩
  rw [hSqrt]
  change ω = ω - c • θ + c • θ
  exact (sub_add_cancel ω (c • θ)).symm

theorem compareShapeVariation_tangentChart_trialNormal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ z : E) (hθ : ‖θ‖ = 1) (hzθ : inner ℝ θ z = 0) (hz : ‖z‖^2 < 1) :
    let c := Real.sqrt (1-‖z‖^2)
    let ω := z + c • θ
    0 < c ∧ ‖ω‖ = 1 ∧ inner ℝ θ ω = c := by
  let c := Real.sqrt (1-‖z‖^2)
  let ω := z + c • θ
  change 0 < c ∧ ‖ω‖ = 1 ∧ inner ℝ θ ω = c
  have hr : 0 < 1 - ‖z‖^2 := sub_pos.mpr hz
  have hcp : 0 < c := Real.sqrt_pos.mpr hr
  have hcs : c^2 = 1 - ‖z‖^2 := Real.sq_sqrt hr.le
  have hθθ : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hSym : inner ℝ z θ = 0 := (real_inner_comm θ z).trans hzθ
  refine ⟨hcp, ?_, ?_⟩
  · have hsq : ‖ω‖^2 = (1 : ℝ)^2 := by
      change ‖z + c • θ‖^2 = (1 : ℝ)^2
      rw [norm_add_sq_real, real_inner_smul_right, hSym, norm_smul,
        Real.norm_eq_abs, abs_of_pos hcp, hθ, mul_one, hcs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · change inner ℝ θ (z + c • θ) = c
    rw [inner_add_right, hzθ, real_inner_smul_right, hθθ, mul_one, zero_add]

end TuranConvex
