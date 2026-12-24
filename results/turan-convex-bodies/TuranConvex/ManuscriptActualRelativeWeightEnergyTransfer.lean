module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

/-- TeX line 998: the actual support density h^(-D) is relatively
close to one. Transfer integrability and the energy comparison from
the weighted angular measure to the literal Haar sphere probability.
Nonnegative f is the actual squared line-profile norm. -/
public theorem manuscript_actual_relative_weight_energy_transfer
    {d : ℕ} (h f : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hC : Continuous h) (hh : ∀ θ, 0 < h θ)
    (hf : Measurable f) (hfn : ∀ θ, 0 ≤ f θ)
    (κ : ℝ) (hκ : κ ≤ 1/2)
    (hClose : ∀ θ, |((h θ)^(d+1))⁻¹-1| ≤ κ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let ω := σ.withDensity (fun θ : sphere (0:E) 1 => ENNReal.ofReal (((h θ)^(d+1))⁻¹))
    Integrable f ω →
      Integrable f σ ∧
      (∫ θ, f θ ∂σ) ≤ 2*(∫ θ, f θ ∂ω) ∧
      |(∫ θ, f θ ∂ω)-(∫ θ, f θ ∂σ)| ≤ κ*(∫ θ, f θ ∂σ) := by
  intro E μ σ ω hI
  let T := sphere (0:E) 1
  let w : T → ℝ := fun θ => ((h θ)^(d+1))⁻¹
  let ew : T → ℝ≥0∞ := fun θ => ENNReal.ofReal (w θ)
  let W : T → ℝ := fun θ => w θ*f θ
  have hw0 (θ : T) : 0 ≤ w θ := inv_nonneg.mpr (pow_nonneg (hh θ).le _)
  have hwMeas : Measurable w :=
    ((hC.pow (d+1)).inv₀ (fun θ => pow_ne_zero _ (hh θ).ne')).measurable
  have heM : Measurable ew := hwMeas.ennreal_ofReal
  have hefin : ∀ᵐ θ ∂σ, ew θ < ∞ := ae_of_all σ (fun _ => ENNReal.ofReal_lt_top)
  have hwReal (θ : T) : (ew θ).toReal = w θ :=
    ENNReal.toReal_ofReal (hw0 θ)
  have hwI : Integrable W σ := by
    have hI' : Integrable f (σ.withDensity ew) := hI
    have h := (integrable_withDensity_iff_integrable_smul' heM hefin).mp hI'
    apply h.congr
    apply ae_of_all
    intro θ
    change (ew θ).toReal • f θ = w θ*f θ
    rw [hwReal θ,smul_eq_mul]
  have hWint : (∫ θ, f θ ∂ω) = ∫ θ, W θ ∂σ := by
    change (∫ θ, f θ ∂σ.withDensity ew) = _
    rw [integral_withDensity_eq_integral_toReal_smul heM hefin]
    apply integral_congr_ae
    apply ae_of_all
    intro θ
    change (ew θ).toReal • f θ = w θ*f θ
    rw [hwReal θ,smul_eq_mul]
  have hwLow (θ : T) : (1:ℝ)/2 ≤ w θ := by
    have hc : |w θ-1| ≤ κ := hClose θ
    linarith only [(abs_le.mp hc).1,hκ]
  have hdom (θ : T) : f θ ≤ 2*W θ := by
    have h := mul_le_mul_of_nonneg_right (hwLow θ) (hfn θ)
    change f θ ≤ 2*(w θ*f θ)
    linarith only [h]
  have hfI : Integrable f σ := (hwI.const_mul 2).mono' hf.aestronglyMeasurable
    (ae_of_all σ (fun θ => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hfn θ)] using hdom θ))
  have hBound := integral_mono_ae hfI (hwI.const_mul 2) (ae_of_all σ hdom)
  rw [integral_const_mul,←hWint] at hBound
  have hErr (θ : T) : ‖W θ-f θ‖ ≤ κ*f θ := by
    rw [Real.norm_eq_abs]
    change |w θ*f θ-f θ| ≤ κ*f θ
    have heq : w θ*f θ-f θ = (w θ-1)*f θ := by ring
    rw [heq,abs_mul,abs_of_nonneg (hfn θ)]
    exact mul_le_mul_of_nonneg_right (hClose θ) (hfn θ)
  have hnorm := norm_integral_le_integral_norm (fun θ => W θ-f θ) (μ := σ)
  have hle := integral_mono_ae (hwI.sub hfI).norm (hfI.const_mul κ) (ae_of_all σ hErr)
  rw [integral_const_mul] at hle
  refine ⟨hfI,hBound,?_⟩
  rw [hWint,←integral_sub hwI hfI]
  simpa only [Real.norm_eq_abs] using hnorm.trans hle

end TuranConvex
