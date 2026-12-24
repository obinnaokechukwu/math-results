module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualCommonVKLPairingTransport
import TuranConvex.ManuscriptActualAngularCommonVLBaselineData
import TuranConvex.ManuscriptActualLBaselineSpectralRowsAE
import TuranConvex.ManuscriptNormalizedSpectralPairingNestedCauchy
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- The line 827 pairing estimate for the literal original K and L, measurable
finite polynomial family, and one actual common V. The error reads the exact
integrable L-defect and support discrepancy; no finite-jet pairing is a premise. -/
public theorem manuscript_actual_common_V_weighted_pairing_line827 (d r : ℕ) :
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
        ∀ (V : E → ℝ), Continuous V → Function.Even V → tsupport V ⊆ ball 0 (1/2) →
          Integrable V → MemLp (fun x => (V x : ℂ)) 2 μ → (∫ x, V x) = 0 →
        let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
          compareShapeVariation_manuscriptLiteralFourier
            ((closedBall (0 : E) 1).indicator (fun _ => (1 : ℂ))) (t • (e : E))
        let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
          compareShapeVariation_manuscriptLiteralFourier
            (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e : E))
        let Ψ := fun (θ : S) (t : ℝ) => compareShapeVariation_manuscriptLiteralFourier
          (L.indicator (fun _ : E => (↑((μ.real L)⁻¹) : ℂ))) ((t/h L θ) • (θ : E))
        let v := fun (X : Set E) (θ : S) (t : ℝ) => compareShapeVariation_manuscriptLiteralFourier
          (fun x => (V x : ℂ)) ((t / h X θ) • (θ : E))
        let κ := (b * ((2 * Real.pi)^(d+1))⁻¹)
        let G := fun (X : Set E) (θ : S) =>
          κ * ∫ ξ : E, (v X θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ
        let A := fun θ : S => κ * ∫ ξ : E, ‖P θ ‖ξ‖ - Ψ θ ‖ξ‖‖^2 ∂μ
        (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
          Integrable A (ω L) → Integrable (G K) (ω K) ∧
          |∫ θ, G K θ ∂ω K| ≤ C *
            (Real.sqrt (∫ θ, A θ ∂ω L) + τ*δ) * Real.sqrt (∫ x, (V x)^2) := by
  intro E μ b ν σ S e h ω
  obtain ⟨Ct,hCt,hTransfer⟩ := manuscript_actual_common_V_K_L_pairing_transport d r
  let C := Ct + Real.sqrt b
  refine ⟨C,add_nonneg hCt (Real.sqrt_nonneg _),?_⟩
  intro K L hK hL hKE hLE hKB hKt hLB hLt q hq τ δ hτ hGap V hVC hVE hVS hVI hV₂ hV0
    Φ P Ψ v κ G A hNorm hA
  obtain ⟨hGKI,hGLI,hDiff⟩ := hTransfer K L hK hL hKE hLE hKB hKt hLB hLt
    q hq τ δ hτ hGap V hVE hVS hVI hV₂ hV0 hNorm
  let J := fun θ : S => κ * ∫ ξ : E, (v L θ ‖ξ‖ * conj (Ψ θ ‖ξ‖)).re ∂μ
  let B := fun θ : S => κ * ∫ ξ : E, ‖v L θ ‖ξ‖‖^2 ∂μ
  obtain ⟨hJI,hJ0,hBI,hBE⟩ :=
    manuscript_actual_angular_common_V_L_baseline_data L hL hLB hLt V hVC
      (hVS.trans ball_subset_closedBall) hVI hV₂ hV0
  change Integrable J (ω L) at hJI
  change (∫ θ, J θ ∂ω L) = 0 at hJ0
  change Integrable B (ω L) at hBI
  change (∫ θ, B θ ∂ω L) = b * ∫ x, (V x)^2 at hBE
  let f := fun (θ : S) (ξ : E) => v L θ ‖ξ‖
  let g := fun (θ : S) (ξ : E) => P θ ‖ξ‖ - Ψ θ ‖ξ‖
  let W := fun (θ : S) => κ * ∫ ξ : E, (f θ ξ * conj (g θ ξ)).re ∂μ
  have hRows₀ := manuscript_actual_L_baseline_spectral_rows_ae r L hL hLB hLt V hVI hV₂ q
  change ∀ᵐ θ : S ∂σ, MemLp (fun ξ : E => P θ ‖ξ‖) 2 μ ∧
    MemLp (fun ξ : E => Ψ θ ‖ξ‖) 2 μ ∧ MemLp (f θ) 2 μ at hRows₀
  have hRows := hRows₀.filter_mono
    (withDensity_absolutelyContinuous σ (fun θ => ↑(Real.toNNReal (((h L θ)^(d+1))⁻¹)))).ae_le
  have hRows' : ∀ᵐ θ ∂ω L, MemLp (f θ) 2 μ ∧ MemLp (g θ) 2 μ := by
    filter_upwards [hRows] with θ hθ
    exact ⟨hθ.2.2,hθ.1.sub hθ.2.1⟩
  have hW : W =ᵐ[ω L] fun θ => G L θ - J θ := by
    filter_upwards [hRows] with θ hθ
    have ip : Integrable (fun ξ : E => (f θ ξ * conj (P θ ‖ξ‖)).re) μ :=
      (hθ.2.2.integrable_mul hθ.1.star).re
    have ij : Integrable (fun ξ : E => (f θ ξ * conj (Ψ θ ‖ξ‖)).re) μ :=
      (hθ.2.2.integrable_mul hθ.2.1.star).re
    have hId : (fun ξ : E => (f θ ξ * conj (g θ ξ)).re) = fun ξ =>
        (f θ ξ * conj (P θ ‖ξ‖)).re - (f θ ξ * conj (Ψ θ ‖ξ‖)).re := by
      funext ξ
      change (f θ ξ * conj (P θ ‖ξ‖ - Ψ θ ‖ξ‖)).re = _
      rw [map_sub,mul_sub,Complex.sub_re]
    change κ * (∫ ξ : E, (f θ ξ * conj (g θ ξ)).re ∂μ) =
      κ * (∫ ξ : E, (f θ ξ * conj (P θ ‖ξ‖)).re ∂μ) -
      κ * (∫ ξ : E, (f θ ξ * conj (Ψ θ ‖ξ‖)).re ∂μ)
    rw [hId,integral_sub ip ij,mul_sub]
  have hWI : Integrable W (ω L) := (hGLI.sub hJI).congr hW.symm
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  have hCS : |∫ θ, W θ ∂ω L| ≤
      Real.sqrt (∫ θ, B θ ∂ω L) * Real.sqrt (∫ θ, A θ ∂ω L) :=
    manuscript_normalized_spectral_pairing_nested_Cauchy (ω L) μ f g κ hκ hRows' hBI hA hWI
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hRoot : Real.sqrt (b * ∫ x : E, (V x)^2 ∂μ) =
      Real.sqrt b * Real.sqrt (∫ x : E, (V x)^2 ∂μ) := Real.sqrt_mul hb0 _
  rw [integral_congr_ae hW,integral_sub hGLI hJI,hJ0,sub_zero,hBE,hRoot] at hCS
  let N := Real.sqrt (∫ x, (V x)^2)
  let η := Real.sqrt (∫ θ, A θ ∂ω L)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hGap e)
  have hTriangle : |∫ θ, G K θ ∂ω K| ≤
      |(∫ θ, G K θ ∂ω K) - ∫ θ, G L θ ∂ω L| + |∫ θ, G L θ ∂ω L| := by
    have H := abs_add_le ((∫ θ, G K θ ∂ω K) - ∫ θ, G L θ ∂ω L) (∫ θ, G L θ ∂ω L)
    rwa [sub_add_cancel] at H
  refine ⟨hGKI,?_⟩
  calc
    _ ≤ Ct * τ * δ * N + (Real.sqrt b * N) * η := hTriangle.trans (add_le_add hDiff hCS)
    _ = (Ct * (τ*δ) + Real.sqrt b * η) * N := by ring
    _ ≤ (C * (η+τ*δ)) * N := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      calc
        _ ≤ C * (τ*δ) + C * η :=
          add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (mul_nonneg hτ hδ)) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCt) (Real.sqrt_nonneg _))
        _ = _ := by
          dsimp only [C]
          ring

end TuranConvex
