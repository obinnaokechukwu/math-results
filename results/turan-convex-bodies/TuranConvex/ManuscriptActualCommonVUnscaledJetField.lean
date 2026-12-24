module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptAmbientLiteralFourierSeries
import TuranConvex.ManuscriptAmbientLocalRayRule
import TuranConvex.ManuscriptUnitBallRestrictedDiscrepancyDomain
import TuranConvex.ManuscriptFiniteMeasureL1L2Cauchy
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set

namespace TuranConvex

/-- Actual one common V: continuous unscaled Fourier jets, their uniform physical
L² bound, and the literal inverse-power rescaling on every direction. -/
public theorem manuscript_actual_common_V_unscaled_jet_field
    {d : ℕ} (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hV : Integrable V)
    (hVS : tsupport V ⊆ closedBall 0 1)
    (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume) (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let b := (volume : Measure E).real (closedBall (0 : E) 1)
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    let J := fun θ : sphere (0 : E) 1 =>
      iteratedDeriv n (fun t : ℝ => F (t • (θ : E))) 0
    Continuous J ∧
      (∀ θ, ‖J θ‖ ≤ Real.sqrt (∫ x, (V x)^2) * Real.sqrt b) ∧
      ∀ (θ : sphere (0 : E) 1) (h : ℝ),
        iteratedDeriv n (fun t : ℝ => F ((t / h) • (θ : E))) 0 =
          ((h^n)⁻¹ : ℝ) • J θ := by
  intro E b F J
  let D : E → ℂ := fun x => (V x : ℂ)
  let B := closedBall (0 : E) 1
  let μ := (volume : Measure E).restrict B
  have hD : Integrable D := hV.ofReal
  have hSupp : Function.support D = Function.support V := by
    ext x
    simp only [Function.mem_support, D, Complex.ofReal_ne_zero]
  have hS : tsupport D ⊆ B := by
    change closure (Function.support D) ⊆ B
    rw [hSupp]
    exact hVS
  have hSupp1 (x : E) (hx : D x ≠ 0) : ‖x‖ ≤ 1 := by
    have h := hS (subset_tsupport D hx)
    simpa only [B,mem_closedBall,dist_zero_right] using h
  let p := manuscriptAmbientFourierMoments D
  have hP : HasFPowerSeriesAt F p 0 :=
    (manuscript_ambient_literal_fourier_has_series D hD 1 hSupp1).hasFPowerSeriesAt
  have hCoeff : ‖p n‖ ≤ (∫ x, ‖D x‖) * (1 / (n.factorial : ℝ)) := by
    simpa only [one_pow] using
      (manuscript_ambient_fourier_moments_bound_and_radius_top D hD 1 hSupp1).1 n
  have hJ (θ : sphere (0 : E) 1) : J θ = (n.factorial : ℝ) • p n (fun _ => (θ : E)) :=
    manuscript_ambient_series_unscaled_ray_at_zero hP (θ : E) n
  obtain ⟨hFin,hDμ,hMass,hNorm,hSq⟩ := manuscript_unit_ball_restricted_discrepancy_domain D hS hV₂
  let _ : IsFiniteMeasure μ := hFin
  have hC := manuscript_finite_measure_L1_L2_cauchy μ D hDμ
  change μ.real univ = b at hMass
  change (∫ x, ‖D x‖ ∂μ) = (∫ x, ‖D x‖) at hNorm
  change (∫ x, ‖D x‖^2 ∂μ) = (∫ x, ‖D x‖^2) at hSq
  rw [hMass,hNorm,hSq] at hC
  have hC' : (∫ x, ‖D x‖) ≤ Real.sqrt (∫ x, (V x)^2) * Real.sqrt b := by
    simpa only [D, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hC
  refine ⟨?_,?_,?_⟩
  · have hfun : J = fun θ : sphere (0 : E) 1 =>
        (n.factorial : ℝ) • p n (fun _ => (θ : E)) := funext hJ
    rw [hfun]
    have hDiag : Continuous (fun θ : sphere (0 : E) 1 => p n (fun _ : Fin n => (θ : E))) :=
      (p n).cont.comp (continuous_pi fun _ => continuous_subtypeVal)
    exact hDiag.const_smul (n.factorial : ℝ)
  · intro θ
    have hθ : ‖(θ : E)‖ = 1 := by
      simpa only [mem_sphere,dist_zero_right] using θ.property
    have hDiag : ‖p n (fun _ => (θ : E))‖ ≤ ‖p n‖ := by
      simpa only [hθ,Finset.prod_const_one,mul_one] using (p n).le_opNorm (fun _ => (θ : E))
    have hFct : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [hJ, norm_smul, Real.norm_of_nonneg hFct.le]
    calc
      _ ≤ (n.factorial : ℝ) * ((∫ x, ‖D x‖) * (1/(n.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (hDiag.trans hCoeff) hFct.le
      _ = ∫ x, ‖D x‖ := by
        rw [one_div, mul_left_comm, mul_inv_cancel₀ hFct.ne', mul_one]
      _ ≤ _ := hC'
  · intro θ h
    rw [manuscript_ambient_series_local_ray_at_zero hP, hJ, smul_smul]
    rw [div_eq_mul_inv,mul_comm (n.factorial : ℝ)]

end TuranConvex
