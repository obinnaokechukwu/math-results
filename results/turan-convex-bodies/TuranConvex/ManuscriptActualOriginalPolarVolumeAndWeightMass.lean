module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TuranConvex.ManuscriptActualOriginalPolarRadialProfile
import TuranConvex.ManuscriptActualBodyRadialVolumeWeightedPolar

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TuranConvex

/-- The manuscript's exact normalized polar volume and mass of dω_K,
built from the original compact symmetric convex K, not a supplied
polar body or synthetic angular binding. -/
public theorem manuscript_actual_original_polar_volume_and_weight_mass
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1))))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let b := μ.real (closedBall (0:E) 1)
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let P : Set E := {y | H y ≤ 1}
    let ωK := σ.withDensity (fun θ : sphere (0:E) 1 => ENNReal.ofReal (((H (θ:E))^(d+1))⁻¹))
    IsCompact P ∧ 0 < b ∧ σ univ = 1 ∧
      μ.real P / b = (∫ θ : sphere (0:E) 1, ((H (θ:E))^(d+1))⁻¹ ∂σ) ∧
      ωK.real univ = μ.real P / b := by
  intro E μ σ b H P ωK
  let R : sphere (0:E) 1 → ℝ := fun θ => (H (θ:E))⁻¹
  obtain ⟨hP,hP0,hRc,hR,hRay⟩ :=
    manuscript_actual_original_polar_radial_profile K hK hc hSym hInterior
  have hV := manuscript_actual_body_radial_volume_weighted_polar P hP hP0 R hRc hR
    (fun θ r hr => hRay θ r hr.le)
  have hVol : μ.real P / b = (∫ θ : sphere (0:E) 1, ((H (θ:E))^(d+1))⁻¹ ∂σ) := by
    simpa only [R, inv_pow] using hV.2.2.2
  let w : sphere (0:E) 1 → ℝ≥0 := fun θ => Real.toNNReal ((R θ)^(d+1))
  have hwM : Measurable w := (continuous_real_toNNReal.comp (hRc.pow _)).measurable
  have hwEq : (fun θ : sphere (0:E) 1 => ENNReal.ofReal (((H (θ:E))^(d+1))⁻¹)) =
      (fun θ => (w θ : ℝ≥0∞)) := by
    funext θ
    change ENNReal.ofReal (((H (θ:E))^(d+1))⁻¹) =
      (Real.toNNReal (((H (θ:E))⁻¹)^(d+1)) : ℝ≥0∞)
    rw [inv_pow]
    rfl
  have hω : ωK = σ.withDensity (fun θ => (w θ : ℝ≥0∞)) := by
    change σ.withDensity (fun θ : sphere (0:E) 1 => ENNReal.ofReal (((H (θ:E))^(d+1))⁻¹)) =
      σ.withDensity (fun θ => (w θ : ℝ≥0∞))
    rw [hwEq]
  have hMass : ωK.real univ = μ.real P / b := by
    calc
      _ = ∫ _θ : sphere (0:E) 1, (1:ℝ) ∂ωK := by
        rw [integral_const, smul_eq_mul, mul_one]
      _ = ∫ θ : sphere (0:E) 1, w θ • (1:ℝ) ∂σ := by
        rw [hω, integral_withDensity_eq_integral_smul hwM]
      _ = ∫ θ : sphere (0:E) 1, ((H (θ:E))^(d+1))⁻¹ ∂σ := by
        apply integral_congr_ae
        apply ae_of_all
        intro θ
        change w θ • (1:ℝ) = ((H (θ:E))^(d+1))⁻¹
        rw [NNReal.smul_def, smul_eq_mul, mul_one]
        change (Real.toNNReal ((R θ)^(d+1)) : ℝ) = _
        rw [Real.coe_toNNReal _ (pow_nonneg (hR θ).le _)]
        rw [inv_pow]
      _ = _ := hVol.symm
  exact ⟨hP,hV.2.1,hV.1,hVol,hMass⟩

end TuranConvex
