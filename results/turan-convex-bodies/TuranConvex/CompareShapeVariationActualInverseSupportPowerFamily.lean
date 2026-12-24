module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationUniformSupportValues
import TuranConvex.CompareShapeVariationInverseSupportPowerTaylor

public section
open Set Metric
namespace TuranConvex

/-- Actual inverse support weights, uniformly along the original support path. -/
theorem compareShapeVariation_actualInverseSupportPowerFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [FiniteDimensional ℝ E]
    (K : ℝ → Set E) (F : ℝ → E → ℝ) (F₀ : E → ℝ)
    (hF₀ : ContinuousOn F₀ (sphere (0:E) 1))
    (hconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ sphere (0:E) 1, |F s θ - F₀ θ| < ε)
    (hSupport : ∀ s : ℝ, s ≠ 0 → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' K s) = 1 + s * F s θ) :
    let d := Module.finrank ℝ E
    let H (s : ℝ) (θ : sphere (0:E) 1) :=
      sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : sphere (0:E) 1,
        |H s θ - 1| ≤ 1/2 ∧
        |(H s θ ^ d)⁻¹ -
          (1 - (d:ℝ)*(H s θ - 1) + ((d:ℝ)*((d:ℝ)+1)/2)*(H s θ - 1)^2)| ≤ ε*s^2 := by
  let d := Module.finrank ℝ E
  let H (s : ℝ) (θ : sphere (0:E) 1) :=
    sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)
  change ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
    ∀ θ : sphere (0:E) 1,
      |H s θ - 1| ≤ 1/2 ∧
      |(H s θ ^ d)⁻¹ -
        (1 - (d:ℝ)*(H s θ - 1) + ((d:ℝ)*((d:ℝ)+1)/2)*(H s θ - 1)^2)| ≤ ε*s^2
  obtain ⟨B,hB,δB,hδB,hbound⟩ := compareShapeVariation_uniformSupportValueBound F F₀ hF₀ hconv
  obtain ⟨C,hC,hTaylor⟩ := compareShapeVariation_inverseSupportPowerTaylor d
  let M : ℝ := C * B^3
  have hM : 0 ≤ M := mul_nonneg hC (pow_nonneg hB _)
  have hB1 : 0 < B+1 := add_pos_of_nonneg_of_pos hB zero_lt_one
  have hM1 : 0 < M+1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  intro ε hε
  let δH : ℝ := (1/2) / (B+1)
  let δE : ℝ := ε / (M+1)
  have hδH : 0 < δH := div_pos (half_pos zero_lt_one) hB1
  have hδE : 0 < δE := div_pos hε hM1
  refine ⟨min δB (min δH δE), lt_min hδB (lt_min hδH hδE), ?_⟩
  intro s hs hsmall θ
  have sB : |s| < δB := hsmall.trans_le (min_le_left _ _)
  have sRest : |s| < min δH δE := hsmall.trans_le (min_le_right _ _)
  have sH : |s| < δH := sRest.trans_le (min_le_left _ _)
  have sE : |s| < δE := sRest.trans_le (min_le_right _ _)
  have hθ : ‖(θ:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using θ.property
  have hHEq : H s θ = 1 + s * F s (θ:E) := hSupport s hs (θ:E) hθ
  have hUEq : H s θ - 1 = s * F s (θ:E) := by rw [hHEq]; ring
  have hBound : |H s θ - 1| ≤ |s| * B := by
    rw [hUEq, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound s hs sB (θ:E) θ.property) (abs_nonneg s)
  have hHmul : |s| * (B+1) < 1/2 := (lt_div_iff₀ hB1).mp sH
  have hEmul : |s| * (M+1) < ε := (lt_div_iff₀ hM1).mp sE
  have hhalf : |H s θ - 1| ≤ 1/2 := by
    have hsB : |s| * B ≤ |s| * (B+1) :=
      mul_le_mul_of_nonneg_left (by linarith only) (abs_nonneg s)
    exact hBound.trans (hsB.trans hHmul.le)
  refine ⟨hhalf, ?_⟩
  have hpow : |H s θ - 1|^3 ≤ (|s| * B)^3 :=
    pow_le_pow_left₀ (abs_nonneg _) hBound _
  have hCoeff : M*|s| ≤ ε := by
    have hle : |s| * M ≤ |s| * (M+1) :=
      mul_le_mul_of_nonneg_left (by linarith only) (abs_nonneg s)
    rw [mul_comm M]
    exact hle.trans hEmul.le
  have hnorm2 : |s|^2 = s^2 := by rw [sq_abs]
  have h1U : 1 + (H s θ - 1) = H s θ := by ring
  calc
    _ ≤ C * |H s θ - 1|^3 := by
      have hT := hTaylor (H s θ - 1) hhalf
      rw [h1U] at hT
      exact hT
    _ ≤ C * (|s| * B)^3 := mul_le_mul_of_nonneg_left hpow hC
    _ = (M*|s|)*s^2 := by rw [← hnorm2, mul_pow]; dsimp only [M]; ring
    _ ≤ ε*s^2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg s)

end TuranConvex
