module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationUniformSupportValues
import TuranConvex.CompareShapeVariationActualInverseSupportPowerFamily
import TuranConvex.CompareShapeVariationOriginalSupportRegularity
import TuranConvex.ManuscriptActualSupportSandwichBodyInclusions
import TuranConvex.ManuscriptActualInverseWeightRelativeBound

open Set Metric

namespace TuranConvex

/-- Original support path supplies the actual near-ball inclusions,
continuous positive support and relative inverse-support weight
bound, all on a common punctured neighborhood. Uses the same K_s
as the actual indicator profiles. -/
public theorem manuscript_actual_original_support_path_relative_weight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [FiniteDimensional ℝ E]
    (K : ℝ → Set E) (F : ℝ → E → ℝ) (F₀ : E → ℝ)
    (hK : ∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty)
    (hF₀ : ContinuousOn F₀ (sphere (0:E) 1))
    (hconv : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ sphere (0:E) 1, |F s θ-F₀ θ| < ε)
    (hSupport : ∀ s : ℝ, s ≠ 0 → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' K s) = 1+s*F s θ) :
    let n := Module.finrank ℝ E
    let h := fun (s : ℝ) (θ : sphere (0:E) 1) =>
      sSup ((fun z : E => inner ℝ (θ:E) z) '' K s)
    ∃ C ≥ 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      IsCompact (K s) ∧ (∀ z ∈ K s, -z ∈ K s) ∧
      closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall (0:E) 2 ∧
      Continuous (h s) ∧ (∀ θ, 0 < h s θ) ∧
      (∀ θ, |(h s θ ^ n)⁻¹-1| ≤ C* |s|) ∧ C* |s| ≤ 1/2 := by
  intro n h
  let D : ℝ := n
  have hD : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨B,hB,δB,hδB,hFB⟩ :=
    compareShapeVariation_uniformSupportValueBound F F₀ hF₀ hconv
  obtain ⟨δI,hδI,hI⟩ :=
    compareShapeVariation_actualInverseSupportPowerFamily K F F₀ hF₀ hconv hSupport
      1 zero_lt_one
  let C := D*B+D*(D+1)/2*B^2+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δC := (1/2)/(C+1)
  have hC1 : 0 < C+1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hδC : 0 < δC := div_pos (half_pos zero_lt_one) hC1
  refine ⟨C,hC,min 1 (min δB (min δI δC)),
    lt_min zero_lt_one (lt_min hδB (lt_min hδI hδC)),?_⟩
  intro s hs hsmall
  have hs1 : |s| ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hsRest := hsmall.trans_le (min_le_right (1:ℝ) _)
  have hsB : |s| < δB := hsRest.trans_le (min_le_left _ _)
  have hsRest₂ := hsRest.trans_le (min_le_right δB _)
  have hsI : |s| < δI := hsRest₂.trans_le (min_le_left _ _)
  have hsC : |s| < δC := hsRest₂.trans_le (min_le_right _ _)
  obtain ⟨hKs,hcv,hsym,hint⟩ := hK s hs
  have hne : (K s).Nonempty := hint.mono interior_subset
  let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K s)
  have hEq (θ : sphere (0:E) 1) : h s θ = H (θ:E) := by
    change sSup ((fun z : E => inner ℝ (θ:E) z) '' K s) =
      sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)
    simp only [real_inner_comm (θ:E)]
  have hBounds (θ : E) (hθ : ‖θ‖ = 1) : (1:ℝ)/2 ≤ H θ ∧ H θ ≤ 2 := by
    let v : sphere (0:E) 1 := ⟨θ,mem_sphere_zero_iff_norm.mpr hθ⟩
    have hh : |H θ-1| ≤ (1:ℝ)/2 := (hI s hs hsI v).1
    exact ⟨by linarith only [(abs_le.mp hh).1],by linarith only [(abs_le.mp hh).2]⟩
  obtain ⟨hBottom,hTop⟩ := manuscript_actual_support_sandwich_body_inclusions (K s) hKs hcv hne hBounds
  have reg := compareShapeVariation_originalSupport_continuous_pos (K s) hKs hcv hsym hint
  have hc : Continuous (h s) := by
    have he : h s = fun θ : sphere (0:E) 1 => H (θ:E) := funext hEq
    rw [he]
    exact reg.1.comp continuous_subtypeVal
  have hp (θ : sphere (0:E) 1) : 0 < h s θ := by
    rw [hEq θ]
    exact reg.2 _ (mem_sphere_zero_iff_norm.mp θ.property)
  have hRel (θ : sphere (0:E) 1) : |(h s θ ^ n)⁻¹-1| ≤ C* |s| := by
    have huEq : H (θ:E)-1 = s*F s (θ:E) := by
      change sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)-1 = _
      rw [hSupport s hs (θ:E) (mem_sphere_zero_iff_norm.mp θ.property)]
      ring
    have hu : |H (θ:E)-1| ≤ B* |s| := by
      rw [huEq,abs_mul,mul_comm |s|]
      exact mul_le_mul_of_nonneg_right (hFB s hs hsB (θ:E) θ.property) (abs_nonneg s)
    have herr : |(H (θ:E)^n)⁻¹-(1-D*(H (θ:E)-1)+D*(D+1)/2*(H (θ:E)-1)^2)| ≤ |s|^2 := by
      simpa only [sq_abs,one_mul] using (hI s hs hsI θ).2
    rw [hEq θ]
    exact manuscript_actual_inverse_weight_relative_bound D B |s| _ _ hD (abs_nonneg s) hs1 hu herr
  have hCsmall : C* |s| ≤ 1/2 := by
    have hm : |s| * (C+1) ≤ (1:ℝ)/2 := ((lt_div_iff₀ hC1).mp hsC).le
    rw [mul_comm C]
    exact (mul_le_mul_of_nonneg_left (show C ≤ C+1 from le_add_of_nonneg_right zero_le_one)
      (abs_nonneg s)).trans hm
  exact ⟨hKs,hsym,hBottom,hTop,hc,hp,hRel,hCsmall⟩

end TuranConvex
