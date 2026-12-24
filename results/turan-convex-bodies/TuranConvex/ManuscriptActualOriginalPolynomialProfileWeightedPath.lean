module
public import TuranConvex.ManuscriptActualPolynomialProfileRelativeWeight
public import TuranConvex.ManuscriptActualOriginalSupportPathRelativeWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- The actual forward weighted version of the manuscript's variation
formula for a fixed reference radial-polynomial family. The original
support path supplies its own near-body inclusions and actual relative
weight; the unweighted precursor is the literal Fourier energy, not a
separate scalar surrogate. -/
public theorem manuscript_actual_original_polynomial_profile_weighted_path
    {d : ℕ} (r : ℕ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (q : ℝ → sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (τ : ℝ → ℝ) (Q : ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (s : ℝ) (θ : S) => sSup ((fun z => inner ℝ (θ:E) z) '' K s)
    let ω := fun s : ℝ => σ.withDensity (fun θ => ↑(Real.toNNReal (((h s θ)^(d+1))⁻¹)))
    let Θ := fun s : ℝ => compareShapeVariation_manuscriptLiteralFourier
      ((K s).indicator (fun _ : E => (↑((μ.real (K s))⁻¹) : ℂ)))
    let ψ := fun (s : ℝ) (θ : S) (t : ℝ) => Θ s ((t/h s θ) • (θ:E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e:E))
    let P := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q s θ)) (t • (e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let A := fun s θ => κ * ∫ ξ : E, ‖P s θ ‖ξ‖ - ψ s θ ‖ξ‖‖^2 ∂μ
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    ContinuousOn F₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ S, |F s θ-F₀ θ| < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' K s) = 1+s*F s θ) →
    (∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      (∀ j, Measurable (fun θ => q s θ j)) ∧ 0 ≤ τ s ∧
      (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P s θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ s)) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      |(∫ θ, A s θ ∂σ)-s^2*Q| ≤ ε*s^2) →
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      Integrable (A s) (ω s) ∧ |(∫ θ, A s θ ∂ω s)-s^2*Q| ≤ ε*s^2 := by
  intro E μ B b σ S e h ω Θ ψ Φ P κ A hK hF₀ hconv hSupport hP hAs ε hε
  obtain ⟨C,hC,δ₀,hδ₀,hWeight⟩ :=
    manuscript_actual_original_support_path_relative_weight K F F₀ hK hF₀ hconv hSupport
  obtain ⟨δP,hδP,hPδ⟩ := hP
  let η := min 1 (ε/2)
  have hη : 0 < η := lt_min zero_lt_one (half_pos hε)
  obtain ⟨δA,hδA,hAδ⟩ := hAs η hη
  let M := C*(|Q| +1)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let δM := (ε/2)/(M+1)
  have hδM : 0 < δM := div_pos (half_pos hε) (by positivity)
  refine ⟨min δ₀ (min δP (min δA δM)),lt_min hδ₀ (lt_min hδP (lt_min hδA hδM)),?_⟩
  intro s hs hsmall
  have hs₀ := hsmall.trans_le (min_le_left _ _)
  have hsR := hsmall.trans_le (min_le_right δ₀ _)
  have hsP := hsR.trans_le (min_le_left _ _)
  have hsR' := hsR.trans_le (min_le_right δP _)
  have hsA := hsR'.trans_le (min_le_left _ _)
  have hsM := hsR'.trans_le (min_le_right δA _)
  obtain ⟨hXs,_,hHalf,hTop,hH,hHp,hRel,hrelHalf⟩ := hWeight s hs hs₀
  obtain ⟨hq,hτ,hNorm⟩ := hPδ s hs hsP
  have hRel' (θ : S) : |((h s θ)^(d+1))⁻¹-1| ≤ C*|s| := by
    simpa only [finrank_euclideanSpace_fin] using hRel θ
  obtain ⟨hI,_,_,hErr⟩ := manuscript_actual_polynomial_profile_relative_weight
    r (K s) hXs hHalf hTop (q s) hq (τ s) hτ (C*|s|) hrelHalf hH hHp hRel' hNorm
  refine ⟨hI,?_⟩
  have hU := hAδ s hs hsA
  have hUup : (∫ θ, A s θ ∂σ) ≤ (|Q| +1)*s^2 := by
    calc
      _ ≤ s^2*Q+η*s^2 := by linarith only [(abs_le.mp hU).2]
      _ ≤ s^2*|Q| +1*s^2 := add_le_add
        (mul_le_mul_of_nonneg_left (le_abs_self Q) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      _ = _ := by ring
  have hBound : |s| *(M+1) ≤ ε/2 := ((lt_div_iff₀ (by positivity : 0 < M+1)).mp hsM).le
  have hD : |(∫ θ, A s θ ∂ω s)-(∫ θ, A s θ ∂σ)| ≤ (ε/2)*s^2 := by
    calc
      _ ≤ C*|s| *(∫ θ, A s θ ∂σ) := hErr
      _ ≤ C*|s| *((|Q| +1)*s^2) := mul_le_mul_of_nonneg_left hUup (mul_nonneg hC (abs_nonneg _))
      _ = (|s| *M)*s^2 := by dsimp only [M]; ring
      _ ≤ (|s| *(M+1))*s^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hBound (sq_nonneg _)
  calc
    _ = |((∫ θ, A s θ ∂ω s)-(∫ θ, A s θ ∂σ))+((∫ θ, A s θ ∂σ)-s^2*Q)| := by congr 1; ring
    _ ≤ |(∫ θ, A s θ ∂ω s)-(∫ θ,A s θ ∂σ)| +|(∫ θ, A s θ ∂σ)-s^2*Q| := abs_add_le _ _
    _ ≤ (ε/2)*s^2+η*s^2 := add_le_add hD hU
    _ ≤ (ε/2)*s^2+(ε/2)*s^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ = _ := by ring

end TuranConvex
