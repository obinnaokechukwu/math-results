module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptLiteralNormalizedProfileParseval
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptActualNormalizedIndicatorPolarLineEnergyAE
import TuranConvex.ManuscriptActualNormalizedPolarLineEnergyAE
import TuranConvex.LiteralFourierManuscriptBallPolynomialSpectralDomain
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- Actual L² rows for the three original profiles in the L baseline.
The polynomial term is paid on every row, and the body and common-V terms
use their literal ambient Fourier profiles and actual normalized polar laws. -/
public theorem manuscript_actual_L_baseline_spectral_rows_ae
    {d : ℕ} (r : ℕ) (L : Set (EuclideanSpace ℝ (Fin (d+1)))) (hL : IsCompact L)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ L)
    (hTop : L ⊆ closedBall 0 2)
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVI : Integrable V)
    (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' L)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (L.indicator (fun _ : E => (↑((μ.real L)⁻¹) : ℂ)))
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e : E))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t / h θ) • (θ : E))
    let v := fun (θ : S) (t : ℝ) => F ((t / h θ) • (θ : E))
    ∀ᵐ θ : S ∂σ, MemLp (fun ξ : E => P θ ‖ξ‖) 2 μ ∧
      MemLp (fun ξ : E => ψ θ ‖ξ‖) 2 μ ∧ MemLp (fun ξ : E => v θ ‖ξ‖) 2 μ := by
  intro E μ b ν σ S e h Θ F P ψ v
  have hB : 0 < b :=
    ENNReal.toReal_pos (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have heS : (e : E) ∈ sphere (0 : E) 1 := e.property
  have he : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp heS
  have hDim : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun n : ℕ => n-1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans
      (Nat.add_sub_cancel d 1)
  have hPos (θ : S) : 0 < h θ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
      (((manuscript_actual_comparison_support_bounds L hL hHalf hTop).2 θ).1)
  have hMem (Z : E → ℂ) (hZC : Continuous Z)
      (hZI : Integrable (fun ξ => ‖Z ξ‖^2) μ) : MemLp Z 2 μ := by
    apply (integrable_norm_rpow_iff hZC.aestronglyMeasurable
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)).mp
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    simpa only [h2r, Real.rpow_two] using hZI
  let D : E → ℂ := fun x => (V x : ℂ)
  have hFC : Continuous F := (compareShapeVariation_literalFourier_continuous_bounded D hVI.ofReal).1
  have hFI : Integrable (fun ξ : E => ‖F ξ‖^2) μ := by
    simpa only [inv_one,Complex.ofReal_one,one_mul] using
      (manuscript_literal_normalized_profile_parseval D hVI.ofReal hV₂ 1 zero_lt_one).1
  have hVF := manuscript_memLp2_actual_normalized_polar_line_energy_ae μ F (hMem F hFC hFI) h hPos
  simp only [hDim] at hVF
  let DΘ := L.indicator (fun _ : E => (↑((μ.real L)⁻¹) : ℂ))
  have hLI : Integrable DΘ :=
    memLp_one_iff_integrable.1 (memLp_indicator_const 1 hL.isClosed.measurableSet.nullMeasurableSet _
      (.inr hL.measure_lt_top.ne))
  have hΘC : Continuous Θ := (compareShapeVariation_literalFourier_continuous_bounded DΘ hLI).1
  have hΨ := manuscript_actual_normalized_indicator_polar_line_L2_ae L hL hPos
  have hRad (A : E → ℂ) (hAC : Continuous A) (θ : S)
      (hI : IntegrableOn (fun t : ℝ => t^d * ‖A (((h θ)⁻¹ * t) • (θ : E))‖^2) (Ioi 0)) :
      MemLp (fun ξ : E => A ((‖ξ‖ / h θ) • (θ : E))) 2 μ := by
    refine hMem _ ?_ ?_
    · exact hAC.comp ((continuous_norm.div_const (h θ)).smul
          (continuous_const : Continuous (fun _ : E => (θ : E))))
    · apply (integrable_fun_norm_addHaar μ (f := fun t : ℝ =>
          ‖A ((t/h θ) • (θ : E))‖^2)).mpr
      simpa only [hDim,smul_eq_mul,div_eq_mul_inv,mul_comm _ ((h θ)⁻¹)] using hI
  have hP (θ : S) : MemLp (fun ξ : E => P θ ‖ξ‖) 2 μ := by
    let Q := manuscriptBallPolynomialDensity (d+1) r (q θ)
    let FP := compareShapeVariation_manuscriptLiteralFourier Q
    have hQ := manuscript_ballPolynomial_spectral_domain (d+1) r (q θ)
    have hPI := (manuscript_literal_normalized_profile_parseval Q hQ.2.1 hQ.2.2 b hB).1
    have hPC : Continuous (fun ξ => Complex.ofReal b⁻¹ * FP ξ) :=
      continuous_const.mul (compareShapeVariation_literalFourier_continuous_bounded Q hQ.2.1).1
    have hEql : (fun ξ : E => P θ ‖ξ‖) = fun ξ => Complex.ofReal b⁻¹ * FP ξ := by
      funext ξ
      exact congrArg (fun z : ℂ => Complex.ofReal b⁻¹ * z)
        (manuscript_ball_polynomial_literal_Fourier_radial (d+1) r (q θ) (e : E) he ξ).symm
    rw [hEql]
    exact hMem _ hPC hPI
  filter_upwards [hΨ,hVF] with θ hθ hν
  exact ⟨hP θ, hRad Θ hΘC θ hθ, hRad F hFC θ hν⟩

end TuranConvex
