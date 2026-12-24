module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_comparison_sphere_weight_mass_bound
    (d : ℕ) (h : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hh : ∀ θ, (1/2 : ℝ) ≤ h θ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let ω := σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
    ω univ < ∞ ∧ ω.real univ ≤ (2 : ℝ)^(d+1) := by
  intro E μ ν σ ω
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hνtop : ν univ ≠ ∞ := measure_ne_top ν univ
  have hσ : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hν0 hνtop]
  let C := (2 : ℝ)^(d+1)
  have hC : 0 ≤ C := pow_nonneg zero_le_two _
  have hW (θ : sphere (0 : E) 1) : ((h θ)^(d+1))⁻¹ ≤ C := by
    have hPos : 0 < h θ := lt_of_lt_of_le (by norm_num) (hh θ)
    calc
      _ ≤ (((1/2 : ℝ))^(d+1))⁻¹ :=
        (inv_le_inv₀ (pow_pos hPos _) (pow_pos (by norm_num : 0 < (1/2 : ℝ)) _)).2
          (pow_le_pow_left₀ (by norm_num) (hh θ) _)
      _ = C := by rw [← inv_pow]; congr 1; norm_num
  have hMono : ω ≤ ENNReal.ofReal C • σ := by
    change σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞)) ≤ _
    rw [← withDensity_const]
    apply withDensity_mono
    exact ae_of_all σ fun θ => ENNReal.ofReal_le_ofReal (hW θ)
  have hmass : ω univ ≤ ENNReal.ofReal C := by
    have H := hMono univ
    rwa [smul_apply,smul_eq_mul,hσ,mul_one] at H
  exact ⟨lt_of_le_of_lt hmass ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hC)⟩

end TuranConvex
