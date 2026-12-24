module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualCommonVPairingCenteredFiniteJetsAE
import TuranConvex.ManuscriptActualCommonVUnscaledJetField
import TuranConvex.ManuscriptCenteredRadialLiteralProfileNorm
import TuranConvex.ManuscriptFiniteWeightedJetPairingTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ENNReal

namespace TuranConvex

/-- Literal comparison line 827, K-to-L transport component. Both sides use the
same actual common V, same polynomial family and reference axis, and the actual
distinct support functions in both argument and polar weight. -/
public theorem manuscript_actual_common_V_K_L_pairing_transport (d r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (X : Set E) (θ : S) => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let ω := fun X : Set E => σ.withDensity (fun θ =>
      ↑(Real.toNNReal (((h X θ)^(d+1))⁻¹)))
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K L : Set E), IsCompact K → IsCompact L →
        (∀ x ∈ K, -x ∈ K) → (∀ x ∈ L, -x ∈ L) →
        closedBall (0 : E) (1/2) ⊆ K → K ⊆ closedBall 0 2 →
        closedBall (0 : E) (1/2) ⊆ L → L ⊆ closedBall 0 2 →
        ∀ (q : S → Fin (r+1) → ℝ), (∀ j, Measurable (fun θ => q θ j)) →
        ∀ (τ δ : ℝ), 0 ≤ τ → (∀ θ, |h K θ - h L θ| ≤ δ) →
        ∀ (V : E → ℝ), Function.Even V → tsupport V ⊆ ball 0 (1/2) →
          Integrable V → MemLp (fun x => (V x : ℂ)) 2 μ → (∫ x, V x) = 0 →
        let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
          compareShapeVariation_manuscriptLiteralFourier
            ((closedBall (0 : E) 1).indicator (fun _ => (1 : ℂ))) (t • (e : E))
        let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
          compareShapeVariation_manuscriptLiteralFourier
            (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e : E))
        let κ := (b * ((2 * Real.pi)^(d+1))⁻¹)
        let G := fun (X : Set E) (θ : S) =>
          κ * ∫ ξ : E, ((compareShapeVariation_manuscriptLiteralFourier
            (fun x => (V x : ℂ)) ((‖ξ‖ / h X θ) • (θ : E))) * conj (P θ ‖ξ‖)).re ∂μ
        (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
          Integrable (G K) (ω K) ∧ Integrable (G L) (ω L) ∧
          |(∫ θ, G K θ ∂ω K) - ∫ θ, G L θ ∂ω L| ≤
            C * τ * δ * Real.sqrt (∫ x, (V x)^2) := by
  intro E μ b ν σ S e h ω
  let H : ℝ := ∑ j : Fin (r+1), (4 : ℝ) * (↑(d+1+2*j.val) : ℝ) *
    2^((d+1+2*j.val)-1)
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hνtop : ν univ ≠ ∞ := measure_ne_top ν univ
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 hνtop]⟩
  obtain ⟨C0,hC0,hCoeff0⟩ := manuscript_centered_radial_coefficients_le_literal_profile_norm d r e
  let C := C0 * Real.sqrt b * H
  refine ⟨C, mul_nonneg (mul_nonneg hC0.le (Real.sqrt_nonneg _)) hH, ?_⟩
  intro K L hK hL hKE hLE hKB hKt hLB hLt q hq τ δ hτ hGap V hVE hVS hVI hV₂ hV0 Φ P κ G hNorm
  have hKL := manuscript_actual_comparison_support_bounds K hK hKB hKt
  have hLL := manuscript_actual_comparison_support_bounds L hL hLB hLt
  let c := fun (j : Fin (r+1)) (e' : S) =>
    ∫ θ : S, (inner ℝ (e' : E) (θ : E))^(2*j.val) ∂σ
  let a := fun (j : Fin (r+1)) (θ : S) =>
    ((q θ j - if j = 0 then 1 else 0) / c j e) * (-1 : ℝ)^j.val
  let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
  let m := fun (j : Fin (r+1)) (θ : S) =>
    (iteratedDeriv (2*j.val) (fun t : ℝ => F (t • (θ : E))) 0).re
  have hVS1 : tsupport V ⊆ closedBall (0 : E) 1 :=
    hVS.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hJet (n : ℕ) := manuscript_actual_common_V_unscaled_jet_field V hVI hVS1 hV₂ n
  let B := Real.sqrt (∫ x, (V x)^2) * Real.sqrt b
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have haM (j : Fin (r+1)) : Measurable (a j) :=
    (((hq j).sub measurable_const).div_const _).mul_const _
  have hmM (j : Fin (r+1)) : Measurable (m j) :=
    (Complex.continuous_re.comp (hJet (2*j.val)).1).measurable
  have hmA (j : Fin (r+1)) (θ : S) : |m j θ| ≤ B :=
    (Complex.abs_re_le_norm _).trans ((hJet (2*j.val)).2.1 θ)
  have haA (j : Fin (r+1)) (θ : S) : |a j θ| ≤ C0 * τ := by
    change |((q θ j - if j = 0 then 1 else 0) / c j e) * (-1 : ℝ)^j.val| ≤ _
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
    exact (Finset.single_le_sum (f := fun i => |(q θ i - if i = 0 then 1 else 0) / c i e|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans
      ((hCoeff0 (q θ)).2.trans (mul_le_mul_of_nonneg_left (hNorm θ) hC0.le))
  let T := fun (X : Set E) (θ : S) =>
    ∑ j : Fin (r+1), (a j θ * m j θ) * ((h X θ)^(2*j.val))⁻¹
  have hT := manuscript_finite_weighted_jet_pairing_transport σ (d+1) r (h K) (h L)
    a m (C0*τ) B δ (mul_nonneg hC0.le hτ) hB hKL.1.measurable hLL.1.measurable
    haM hmM (fun θ => (hKL.2 θ).1) (fun θ => (hLL.2 θ).1) hGap haA hmA
  have hAE (X : Set E) (hX : IsCompact X) (hs : ∀ x ∈ X, -x ∈ X)
      (hXB : closedBall (0 : E) (1/2) ⊆ X) (hlo : ∀ θ, (1/2 : ℝ) ≤ h X θ) :
      T X =ᵐ[ω X] G X := by
    have hPos (θ : S) : 0 < h X θ := (by norm_num : (0 : ℝ) < 1/2).trans_le (hlo θ)
    have hP := manuscript_actual_common_V_pairing_centered_finite_jets_ae
      r X hX hs hXB hPos V hVE hVS hVI hV₂ hV0 e q
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous σ _).ae_le
    filter_upwards [hP] with θ hθ
    change G X θ = ∑ j : Fin (r+1),
      ((q θ j - if j = 0 then 1 else 0) / c j e) * ((-1 : ℝ)^j.val *
        (iteratedDeriv (2*j.val) (fun t : ℝ => F ((t/h X θ) • (θ : E))) 0).re) at hθ
    rw [hθ]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hJet (2*j.val)).2.2 θ (h X θ),Complex.smul_re]
    change ((((q θ j - if j = 0 then 1 else 0) / c j e) * (-1 : ℝ)^j.val) * m j θ) *
      ((h X θ)^(2*j.val))⁻¹ =
      ((q θ j - if j = 0 then 1 else 0) / c j e) *
        ((-1 : ℝ)^j.val * (((h X θ)^(2*j.val))⁻¹ * m j θ))
    ring
  have hKAE := hAE K hK hKE hKB fun θ => (hKL.2 θ).1
  have hLAE := hAE L hL hLE hLB fun θ => (hLL.2 θ).1
  change Integrable (T K) (ω K) ∧ Integrable (T L) (ω L) ∧
    |(∫ θ, T K θ ∂ω K) - ∫ θ, T L θ ∂ω L| ≤ (C0*τ)*B*δ*H at hT
  refine ⟨hT.1.congr hKAE,hT.2.1.congr hLAE,?_⟩
  rw [← integral_congr_ae hKAE,← integral_congr_ae hLAE]
  refine hT.2.2.trans_eq ?_
  dsimp only [C,B]
  ring

end TuranConvex
