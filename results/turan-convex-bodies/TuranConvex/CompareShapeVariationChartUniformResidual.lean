module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationChartSegmentGeometry
import TuranConvex.CompareShapeVariationChartPointwiseResidual
import TuranConvex.CompareShapeVariationUniformGradientFamily

public section

namespace TuranConvex

theorem compareShapeVariation_intrinsicChartUniformResidual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (U F : ℝ → E → ℝ) (Gs : ℝ → E → E) (G : E → E) (C : ℝ) (hC : 0 ≤ C)
    (hscale : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → U s x = s * F s x)
    (htan : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (Gs s x) x = 0)
    (hF : ∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (Gs s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hG : ContinuousOn G (Metric.sphere (0 : E) 1))
    (hconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ Metric.sphere (0 : E) 1, ‖Gs s x-G x‖ < ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ z : E, ‖θ‖ = 1 → inner ℝ θ z = 0 → ‖z‖ ≤ C * |s| →
        |U s (z + Real.sqrt (1-‖z‖^2) • θ) - U s θ -
          inner ℝ (s • Gs s θ) z| ≤ ε*s^2 := by
  obtain ⟨M, hM₀, hfamily⟩ :=
    compareShapeVariation_uniformSphereGradientFamily Gs G (2*C)
      (mul_nonneg (by norm_num) hC) hG hconv
  intro ε hε
  let q : ℝ := ε/(4*(C+1))
  have hC₁ : 0 < C+1 := by linarith
  have hden : 0 < 4*(C+1) := mul_pos (by norm_num) hC₁
  have hq : 0 < q := div_pos hε hden
  have hqeq : q*(4*(C+1)) = ε := div_mul_cancel₀ _ hden.ne'
  have hden₂ : 0 < 2*(M+1)*(C+1) := by positivity
  obtain ⟨a, ha, hfamilyq⟩ := hfamily q hq
  refine ⟨min a (min ((1/2)/(C+1)) (q/(2*(M+1)*(C+1)))),
    lt_min ha (lt_min (div_pos (by norm_num) hC₁) (div_pos hq hden₂)), ?_⟩
  intro s hs hsδ θ z hθ horth hz
  have hsa := hsδ.trans_le (min_le_left _ _)
  have hsb := hsδ.trans_le (min_le_right _ _)
  have hshalf := (lt_div_iff₀ hC₁).mp (hsb.trans_le (min_le_left _ _))
  have hsq := (lt_div_iff₀ hden₂).mp (hsb.trans_le (min_le_right _ _))
  have hzhalf : ‖z‖ ≤ (1:ℝ)/2 := by
    linarith only [hz, hshalf, abs_nonneg s,
      show |s| * (C+1) = C * |s|+|s| by ring]
  have hbz : 2*M*‖z‖ ≤ q := by
    have hmul := mul_le_mul_of_nonneg_left hz (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM₀)
    have hcoeff : 2*M*C ≤ 2*(M+1)*(C+1) := by
      nlinarith only [hM₀, hC]
    have hh := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg s)
    nlinarith only [hmul, hh, hsq]
  obtain ⟨gb, go⟩ := hfamilyq s hs hsa
  have hsph (x : E) (hx : ‖x‖ = 1) : x ∈ Metric.sphere (0:E) 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hx
  have hp := compareShapeVariation_intrinsicChartPointwiseResidual
    (F s) (Gs s) θ z (3*q) M hθ horth hzhalf (htan s hs) (hF s hs)
    (fun x hx => gb x (hsph x hx)) (by
      intro x hx hch
      exact (go x (hsph x hx) θ (hsph θ hθ)
        (by linarith only [hch, hz, show 2*C * |s| = 2*(C * |s|) by ring])).le)
  let x := z + Real.sqrt (1-‖z‖^2) • θ
  have hx : ‖x‖ = 1 := by
    have hsite := compareShapeVariation_physicalChartSegmentGeometry θ z 1 hθ horth hzhalf
      zero_le_one le_rfl
    simpa only [one_pow, one_mul, one_smul] using hsite.2.1
  change |U s x - U s θ - inner ℝ (s • Gs s θ) z| ≤ ε*s^2
  change |F s x - F s θ - inner ℝ (Gs s θ) z| ≤ (3*q+2*M*‖z‖)*‖z‖ at hp
  rw [hscale s hs x hx, hscale s hs θ hθ, real_inner_smul_left,
    ← mul_sub, ← mul_sub, abs_mul]
  calc
    _ ≤ |s| * ((3*q+2*M*‖z‖)*‖z‖) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ ≤ |s| * (4*q*(C * |s|)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul (by linarith only [hbz]) hz (norm_nonneg _) (by positivity)
    _ ≤ |s| * (4*q*((C+1) * |s|)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = ε*s^2 := by
      calc
        _ = (q*(4*(C+1))) * |s| ^ 2 := by ring
        _ = ε*s^2 := by rw [hqeq, sq_abs]

end TuranConvex
