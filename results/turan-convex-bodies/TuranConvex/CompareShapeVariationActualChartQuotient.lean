module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationChartSegmentGeometry
import TuranConvex.CompareShapeVariationQuotientScaledResidual

public section
namespace TuranConvex

theorem compareShapeVariation_actualChartQuotientBudget
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E → ℝ) (θ z g : E) (τ C B M η : ℝ)
    (hθ : ‖θ‖ = 1) (horth : inner ℝ θ z = 0)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ C*τ) (hzsmall : ‖z‖ ≤ (1:ℝ)/2)
    (hg : ‖g‖ ≤ M*τ) (ha : |U θ| ≤ B*τ)
    (he : |U (z+Real.sqrt (1-‖z‖^2) • θ)-U θ-inner ℝ g z| ≤ η*τ^2) :
    let c := Real.sqrt (1-‖z‖^2)
    |(1+U (z+c • θ))/c - (1+U θ+inner ℝ g z+‖z‖^2/2)| ≤
      (2*η+(2*C^2*B+2*M*C^3+3*C^4)*τ)*τ^2 := by
  let c := Real.sqrt (1-‖z‖^2)
  let a := U θ
  let b := inner ℝ g z
  let e := U (z+c • θ)-a-b
  let t := ‖z‖^2
  have hc : (1:ℝ)/2 ≤ c := by
    have hh := compareShapeVariation_physicalChartSegmentGeometry θ z 1 hθ horth hzsmall
      zero_le_one le_rfl
    simpa only [one_pow, one_mul] using hh.1
  have ht : 0 ≤ t := sq_nonneg _
  have htz : t ≤ C^2*τ^2 := by
    have hh := (sq_le_sq₀ (norm_nonneg z) (mul_nonneg hC hτ)).mpr hz
    simpa only [mul_pow] using hh
  have hts : t ≤ ((1:ℝ)/2)^2 :=
    (sq_le_sq₀ (norm_nonneg z) (by linarith)).mpr hzsmall
  change t ≤ ((1:ℝ)/2)^2 at hts
  have hsqrt : c^2 = 1-t := Real.sq_sqrt (by linarith only [hts])
  have hc₁ : c ≤ 1 := by
    apply (sq_le_sq₀ (by linarith only [hc]) zero_le_one).mp
    rw [hsqrt, one_pow]
    exact sub_le_self _ ht
  have hb : |b| ≤ (M*C)*τ^2 := by
    have hh := (abs_real_inner_le_norm g z).trans
      (mul_le_mul hg hz (norm_nonneg z) (mul_nonneg hM hτ))
    have hMul : (M*τ)*(C*τ) = (M*C)*τ^2 := by ring
    rwa [hMul] at hh
  have hh := compareShapeVariation_quotientScaledResidual a b e t c τ η B (M*C) (C^2)
    hτ hτ₁ ht hc hc₁ hsqrt hB (mul_nonneg hM hC) (sq_nonneg C) ha hb he htz
  have hnum : 1+a+b+e = 1+U (z+c • θ) := by dsimp only [e]; ring
  have hpol : 2*C^2*B+2*C^2*(M*C)+3*(C^2)^2 = 2*C^2*B+2*M*C^3+3*C^4 := by ring
  rw [hnum, hpol] at hh
  exact hh

end TuranConvex
