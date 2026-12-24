module
public import TuranConvex.ManuscriptActualOriginalFiniteMomentComparisonComplexValue
public import TuranConvex.ManuscriptActualOriginalTuranValueAndGainComparable
import TuranConvex.ComparisonLittleOReferenceCutoff
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate
namespace TuranConvex

/-- The actual fixed-reference shape/value implication with little-o reference error of the original
finite-moment comparison. All data are the literal Fourier profiles,
body volumes, true support functions and angular measures from §6.
A vanishing relative reference error suffices (no second-order reference norm bound needed). Only its mathematical predecessor rates are inputs; the comparison,
smallness gates, and actual extremal value and competitor bounds are
proved here. No bound uniform in the polynomial degree is required
except the universal coefficient four and the dimension-only factor. -/
public theorem manuscript_actual_fixed_reference_shape_cutoff_little_o
    {d : ℕ} (r : ℕ)
    (K L : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (q : ℝ → sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (τ δ : ℝ → ℝ) (Q Cτ' Cδ : ℝ)
    (hCτ' : 0 ≤ Cτ') (hCδ : 0 ≤ Cδ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let S := sphere (0 : E) 1
    let e₀ : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (X : Set E) (θ : S) => sSup ((fun y => inner ℝ (θ:E) y) '' X)
    let ω := fun X : Set E => σ.withDensity (fun θ => ↑(Real.toNNReal (((h X θ)^(d+1))⁻¹)))
    let Θ := fun X : Set E => compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0 : E) 1).indicator (fun _ => (1 : ℂ))) (t • (e₀:E))
    let P := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q s θ)) (t • (e₀:E))
    let A := fun (s : ℝ) (X : Set E) (θ : S) => (b*κ) * ∫ ξ : E,
      ‖P s θ ‖ξ‖-Θ X ((‖ξ‖ / h X θ) • (θ:E))‖^2 ∂μ
    let W := fun s : ℝ => ∫ θ, A s (K s) θ ∂ω (K s)
    let M := (2 : ℝ)^(d+1)
    let D_K := fun s (f : E → ℝ) =>
      let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
      let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
        compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
      κ * ∫ ξ : E, ‖F ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
    (∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      IsCompact (K s) ∧ IsCompact (L s) ∧ Convex ℝ (K s) ∧
      (∀ x ∈ K s, -x ∈ K s) ∧ (∀ x ∈ L s, -x ∈ L s) ∧
      closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 ∧
      closedBall (0:E) (1/2) ⊆ L s ∧ L s ⊆ closedBall 0 2 ∧
      (∀ j, Measurable (fun θ => q s θ j)) ∧
      0 ≤ τ s ∧ τ s ≤ Cτ'* |s| ∧ 0 ≤ δ s ∧ δ s ≤ Cδ* |s| ∧
      (∀ θ, |h (K s) θ-h (L s) θ| ≤ δ s) ∧
      (∀ θ, Real.sqrt ((b*κ)*∫ ξ : E, ‖P s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ≤ τ s)) →
    (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      Real.sqrt (∫ θ, A s (L s) θ ∂ω (L s)) ≤ e*|s|) →
    (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      |W s-s^2*Q| ≤ e*s^2) →
    ∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      let V := manuscriptComplexTuranValue (K s)/μ.real (K s)-1
      let B := (4*Q+e)*s^2
      0 ≤ V ∧ V ≤ M^2*B ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s) ≤ ∫ x, f x →
        D_K s f ≤ (M^2*(4*Real.sqrt M+5))*(Real.sqrt B+B) := by
  intro E μ b κ σ S e₀ h ω Θ Φ P A W M D_K hData hEta hW e he
  obtain ⟨Cτ,Cε,Cstar,hCτ,hCε,hCstar,hComp⟩ :=
    manuscript_actual_original_finite_moment_comparison_complex_value d r
  obtain ⟨a,ha,hD⟩ := hData
  let η := fun s : ℝ => Real.sqrt (∫ θ, A s (L s) θ ∂ω (L s))
  have hEta0 (s : ℝ) : 0≤η s := Real.sqrt_nonneg _
  have hScalarData : ∃ a'>0, ∀ s:ℝ,s≠0→|s|<a' →
      0≤τ s ∧ τ s≤Cτ'* |s| ∧ 0≤δ s ∧ δ s≤Cδ* |s| := by
    refine ⟨a,ha,?_⟩
    intro s hs hsmall
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hτ,hτB,hδ,hδB,_,_⟩ := hD s hs hsmall
    exact ⟨hτ,hτB,hδ,hδB⟩
  obtain ⟨aCut,haCut,hCut⟩ :=
    comparison_little_o_reference_cutoff Q Cstar Cτ Cε Cτ' Cδ
      hCstar hCτ hCε hCτ' hCδ W τ δ η hEta0 hScalarData hEta hW e he
  refine ⟨min a aCut,lt_min ha haCut,?_⟩
  intro s hs hsmall
  have hsA := hsmall.trans_le (min_le_left _ _)
  have hsCut := hsmall.trans_le (min_le_right _ _)
  obtain ⟨hK,hL,hcv,hKE,hLE,hKB,hKt,hLB,hLt,hq,hτ,_,_,_,hδbound,hNorm⟩ :=
    hD s hs hsA
  obtain ⟨hτSmall,hεSmall,hBound⟩ := hCut s hs hsCut
  have hOut := hComp (K s) (L s) hK hL hcv hKE hLE hKB hKt hLB hLt (q s) hq
    (τ s) (δ s) hτ hδbound hNorm hτSmall hεSmall
  let B := (4*Q+e)*s^2
  have hValue : b/μ.real (K s)-b/manuscriptComplexTuranValue (K s) ≤ B :=
    hOut.2.1.trans hBound
  obtain ⟨_,_,hGain⟩ := manuscript_actual_original_turan_value_and_gain_comparable
    (K s) hK hcv hKE hKB hKt
  obtain ⟨hV0,hV⟩ := hGain B hValue
  refine ⟨hV0,hV,?_⟩
  intro f hf hfI
  have hF := hOut.2.2 f hf hfI
  have hCoeff : 0 ≤ M^2*(4*Real.sqrt M+5) := by positivity
  exact hF.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hBound) hBound) hCoeff)

end TuranConvex
