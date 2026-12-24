module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualCommonVWeightedPairingLine827
import TuranConvex.ManuscriptActualEtaProfileEnergyIntegrable

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- Original line 827 pairing estimate with both actual η_X energy domains
constructed from the same measurable polynomial family. This version requires
neither angular defect integrability nor a line-pairing certificate as a premise. -/
public theorem manuscript_actual_common_V_weighted_pairing_line827_with_actual_eta (d r : ℕ) :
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
        let v := fun (X : Set E) (θ : S) (t : ℝ) => compareShapeVariation_manuscriptLiteralFourier
          (fun x => (V x : ℂ)) ((t / h X θ) • (θ : E))
        let κ := (b * ((2 * Real.pi)^(d+1))⁻¹)
        let G := fun (X : Set E) (θ : S) =>
          κ * ∫ ξ : E, (v X θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ
        let A := fun (X : Set E) (θ : S) => κ * ∫ ξ : E,
          ‖P θ ‖ξ‖ - compareShapeVariation_manuscriptLiteralFourier
            (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ))) ((‖ξ‖ / h X θ) • (θ : E))‖^2 ∂μ
        (∀ θ, Real.sqrt (κ * ∫ ξ : E, ‖P θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ) ≤ τ) →
          Integrable (A K) (ω K) ∧ Integrable (A L) (ω L) ∧ Integrable (G K) (ω K) ∧
          |∫ θ, G K θ ∂ω K| ≤ C *
            (Real.sqrt (∫ θ, A L θ ∂ω L) + τ*δ) * Real.sqrt (∫ x, (V x)^2) := by
  intro E μ b ν σ S e h ω
  obtain ⟨C,hC,hBound⟩ := manuscript_actual_common_V_weighted_pairing_line827 d r
  refine ⟨C,hC,?_⟩
  intro K L hK hL hKE hLE hKB hKt hLB hLt q hq τ δ hτ hGap V hVC hVE hVS hVI hV₂ hV0
    Φ P v κ G A hNorm
  have hAK : Integrable (A K) (ω K) :=
    (manuscript_actual_eta_profile_energy_integrable r K hK hKB hKt q hq τ hτ hNorm).1
  have hAL : Integrable (A L) (ω L) :=
    (manuscript_actual_eta_profile_energy_integrable r L hL hLB hLt q hq τ hτ hNorm).1
  exact ⟨hAK,hAL,
    hBound K L hK hL hKE hLE hKB hKt hLB hLt q hq τ δ hτ hGap V hVC hVE hVS hVI hV₂ hV0
      hNorm hAL⟩

end TuranConvex
