module
public import TuranConvex.ManuscriptActualOriginalC1Density
public import TuranConvex.ManuscriptActualGeometricResidualSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open MeasureTheory Metric Set
open scoped ENNReal
namespace TuranConvex

/-- The polynomial approximants to the actual original support-body
path make the genuine geometric quadratic residual as small as desired.
This is the quantitative endpoint needed when the manuscript finally
lets p approach g, without a new spectral or sign premise. -/
theorem manuscript_actual_original_C1_quadratic_residual_approximation
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let T := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let D : ℝ := (d+1:ℕ)
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ T → ContinuousOn G₀ T →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) (sphere (0:E) 1)) →
    ∀ ε > 0, ∃ P : MvPolynomial (Fin (d+1)) ℝ,
      (∀ z : Fin (d+1) → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) ∧
      (∀ x : T, |MvPolynomial.eval x.val.ofLp P-F₀ x.val| < ε ∧
        ‖compareShapeVariation_polynomialTangentGradient (d+1) P x.val-G₀ x.val‖ < ε) ∧
      (let f (x : T) := F₀ x.val-MvPolynomial.eval x.val.ofLp P
       let g (x : T) := G₀ x.val-compareShapeVariation_polynomialTangentGradient (d+1) P x.val
       |D/2*(∫ θ, ‖g θ‖^2 ∂σ)-D^2*((∫ θ,(f θ)^2 ∂σ)-(∫ θ,f θ ∂σ)^2)| ≤ ε) := by
  intro E T μ σ D hK htan hF hFc hGc hv hg hSupport hGcont ε hε
  let B := D+4*D^2
  have hB : 0 ≤ B := by dsimp [B,D]; positivity
  let δ := min ε (min 1 (ε/(B+1)))
  have hδ : 0 < δ := lt_min hε (lt_min zero_lt_one (div_pos hε (by linarith)))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδone : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδB : δ ≤ ε/(B+1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨P,hPe,hP⟩ := manuscript_actual_original_C1_density K F F₀ G G₀
    hK htan hF hv hg hSupport hGcont δ hδ
  let f : C(T,ℝ) := ⟨fun x => F₀ x.val, continuousOn_iff_continuous_domRestrict.mp hFc⟩
  let g : C(T,E) := ⟨fun x => G₀ x.val, continuousOn_iff_continuous_domRestrict.mp hGc⟩
  have hf (x : T) : |f x-MvPolynomial.eval x.val.ofLp P| ≤ δ := by
    change |F₀ x.val-MvPolynomial.eval x.val.ofLp P| ≤ δ
    rw [abs_sub_comm]
    exact (hP x).1.le
  have hg' (x : T) : ‖g x-compareShapeVariation_polynomialTangentGradient (d+1) P x.val‖ ≤ δ := by
    change ‖G₀ x.val-compareShapeVariation_polynomialTangentGradient (d+1) P x.val‖ ≤ δ
    rw [norm_sub_rev]
    exact (hP x).2.le
  have hQ := manuscript_actual_geometric_residual_small f g P δ hδ.le hf hg'
  have hBound : B*δ^2 ≤ ε := by
    have hsq : δ^2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
    have hmul : B*δ^2 ≤ B*δ := mul_le_mul_of_nonneg_left hsq hB
    have hplus : B*δ ≤ (B+1)*δ := by nlinarith only [hδ.le]
    have hlast : (B+1)*δ ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ (by linarith)).mp hδB
    exact hmul.trans (hplus.trans hlast)
  refine ⟨P,hPe,fun x => ⟨(hP x).1.trans_le hδε,(hP x).2.trans_le hδε⟩,?_⟩
  exact hQ.trans hBound

end TuranConvex
