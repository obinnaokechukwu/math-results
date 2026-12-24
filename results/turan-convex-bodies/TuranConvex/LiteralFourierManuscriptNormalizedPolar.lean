module
public import TuranConvex.LiteralFourierManuscriptPolarChart
public import TuranConvex.LiteralFourierManuscriptPositiveRayScale
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_normalized_support_polar_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℂ) (hf : Integrable f μ)
    (h : sphere (0 : E) 1 → ℝ) (hh : ∀ θ, 0 < h θ) :
    let d := Module.finrank ℝ E
    let b := μ.real (closedBall (0 : E) 1)
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    (∫ x, f x ∂μ) =
      ((d : ℝ) * b) • ∫ θ, ((h θ)^d)⁻¹ •
        (∫ t in Ioi (0 : ℝ), t^(d-1) • f (((h θ)⁻¹ * t) • (θ : E))) ∂σ := by
  let d := Module.finrank ℝ E
  let n := d-1
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let ρ := Measure.volumeIoiPow n
  let R (θ : sphere (0 : E) 1) := ((h θ)^d)⁻¹ •
    (∫ t in Ioi (0 : ℝ), t^n • f (((h θ)⁻¹ * t) • (θ : E)))
  have hd : 0 < d := Module.finrank_pos
  have hnd : n+1 = d := Nat.sub_add_cancel hd
  have hrad (θ : sphere (0 : E) 1) :
      (∫ r : Ioi (0 : ℝ), f ((r : ℝ) • (θ : E)) ∂ρ) = R θ := by
    have hwmeas : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ)^n)) :=
      (measurable_subtypeVal.pow_const n).real_toNNReal
    calc
      _ = ∫ r in Ioi (0 : ℝ), r^n • f (r • (θ : E)) := by
        simp only [ρ, Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul hwmeas,
          integral_subtype_comap measurableSet_Ioi
            (fun r => Real.toNNReal (r^n) • f (r • (θ : E)))]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change Real.toNNReal (r^n) • f (r • (θ : E)) = r^n • f (r • (θ : E))
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
      _ = R θ := by
        simpa only [R, hnd] using
          manuscript_positive_ray_support_rescale n (h θ) (hh θ) (fun r : ℝ => f (r • (θ : E)))
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hνtop : ν univ ≠ ∞ := measure_ne_top ν univ
  have hre : ν = (ν univ) • σ := by
    change ν = (ν univ) • ((ν univ)⁻¹ • ν)
    rw [smul_smul, ENNReal.mul_inv_cancel hν0 hνtop, one_smul]
  have hmass : (ν univ).toReal = (d : ℝ) * μ.real (closedBall (0 : E) 1) := by
    change ν.real univ = _
    rw [show ν = μ.toSphere from rfl, Measure.toSphere_real_apply_univ,
      μ.addHaar_real_closedBall_eq_addHaar_real_ball]
  have hpolar := (manuscript_physical_polar_integral μ f hf).2
  change (∫ x, f x ∂μ) =
    ((d : ℝ) * μ.real (closedBall (0 : E) 1)) • ∫ θ, R θ ∂σ
  calc
    _ = ∫ θ, ∫ r : Ioi (0 : ℝ), f ((r : ℝ) • (θ : E)) ∂ρ ∂ν := hpolar
    _ = ∫ θ, R θ ∂ν := integral_congr_ae (ae_of_all _ hrad)
    _ = _ := by
      calc
        (∫ θ, R θ ∂ν) = ∫ θ, R θ ∂((ν univ) • σ) :=
          congrArg (fun m : Measure (sphere (0 : E) 1) => ∫ θ, R θ ∂m) hre
        _ = _ := by rw [integral_smul_measure, hmass]

end TuranConvex
