module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

open Set Metric MeasureTheory
open scoped ENNReal

namespace TuranConvex

/-- The exact cone average for the actual Haar sphere measure. The radial
unit cutoff contributes the factor 1/dimension and the origin has true
zero measure. This is one input to the genuine latitude formula. -/
public theorem manuscript_spherical_cone_average_from_haar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℂ) :
    (∫ x in ball (0:E) 1, f (‖x‖⁻¹ • x) ∂μ) =
      (∫ ω : sphere (0:E) 1, f (ω:E) ∂μ.toSphere) * ((Module.finrank ℝ E:ℕ):ℂ)⁻¹ := by
  let B := ball (0:E) 1
  let S := sphere (0:E) 1
  let ν := μ.toSphere
  let N := Module.finrank ℝ E
  let ρ := Measure.volumeIoiPow (N-1)
  let U := ({0}ᶜ : Set E)
  let R := Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))
  let b := R.indicator (fun _ : Ioi (0:ℝ) => (1:ℂ))
  let F := B.indicator (fun x : E => f (‖x‖⁻¹ • x))
  let e := (homeomorphUnitSphereProd E).toMeasurableEquiv
  have hU : MeasurableSet U := (measurableSet_singleton (0:E)).compl
  have hPr : MeasurePreserving e (μ.comap ((↑) : U → E)) (ν.prod ρ) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hF (ω : S) (r : Ioi (0:ℝ)) : F (r.val • (ω:E)) = f (ω:E)*b r := by
    have hr : 0 < (r:ℝ) := r.property
    have hω : ‖(ω:E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
    have hn : ‖r.val • (ω:E)‖ = r.val := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hω,mul_one]
    have hnorm : ‖r.val • (ω:E)‖⁻¹ • (r.val • (ω:E)) = (ω:E) := by
      rw [hn,inv_smul_smul₀ hr.ne']
    have hB : r.val • (ω:E) ∈ B ↔ r.val < 1 := by
      change r.val • (ω:E) ∈ ball (0:E) 1 ↔ _
      rw [mem_ball_zero_iff,hn]
    by_cases ht : r.val < 1
    · have hrt : r ∈ R := ht
      simp only [F,b,indicator_of_mem (hB.mpr ht),indicator_of_mem hrt,hnorm,mul_one]
    · have hrt : r ∉ R := ht
      simp only [F,b,indicator_of_notMem (fun h => ht (hB.mp h)),indicator_of_notMem hrt,mul_zero]
  have hN : 0 < N := Module.finrank_pos
  have hR : ρ R = ENNReal.ofReal ((N:ℝ)⁻¹) := by
    change Measure.volumeIoiPow (N-1) (Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))) = _
    rw [Measure.volumeIoiPow_apply_Iio]
    change ENNReal.ofReal ((1:ℝ)^(N-1+1)/(((N-1:ℕ):ℝ)+1)) = _
    have hD : ((N-1:ℕ):ℝ)+1 = (N:ℝ) := by
      calc
        _ = ((N-1+1:ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_one]
        _ = _ := congrArg (fun n : ℕ => (n:ℝ)) (Nat.sub_add_cancel hN)
    rw [hD,one_pow,one_div]
  have hb : (∫ r, b r ∂ρ) = (N:ℂ)⁻¹ := by
    change (∫ r : Ioi (0:ℝ), R.indicator (fun _ : Ioi (0:ℝ) => (1:ℂ)) r ∂ρ) = _
    rw [integral_indicator (show MeasurableSet R from measurableSet_Iio),setIntegral_const,measureReal_def,hR,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N)),Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_natCast,mul_one]
  have hChart : (∫ x : E, F x ∂μ) =
      ∫ p : S × Ioi (0:ℝ), F (p.2.val • (p.1:E)) ∂(ν.prod ρ) := by
    let Fu := fun x : U => F x.val
    calc
      _ = ∫ x : U, Fu x ∂(μ.comap ((↑) : U → E)) := by
        rw [integral_subtype_comap hU F]
        change (∫ x : E, F x ∂μ) = ∫ x : E, F x ∂(μ.restrict ({0}ᶜ : Set E))
        rw [restrict_compl_singleton]
      _ = _ := by
        have hh := (MeasurePreserving.symm e hPr).integral_comp' Fu
        change (∫ p : S × Ioi (0:ℝ), F ((homeomorphUnitSphereProd E).symm p).val ∂(ν.prod ρ)) =
          ∫ x : U, Fu x ∂(μ.comap ((↑) : U → E)) at hh
        simpa only [homeomorphUnitSphereProd_symm_apply_coe] using hh.symm
  calc
    _ = ∫ x : E, F x ∂μ := (integral_indicator isOpen_ball.measurableSet).symm
    _ = ∫ p : S × Ioi (0:ℝ), F (p.2.val • (p.1:E)) ∂(ν.prod ρ) := hChart
    _ = ∫ p : S × Ioi (0:ℝ), f (p.1:E)*b p.2 ∂(ν.prod ρ) := by
      exact integral_congr_ae (Filter.Eventually.of_forall (fun p => hF p.1 p.2))
    _ = (∫ ω : S, f (ω:E) ∂ν) * (∫ r : Ioi (0:ℝ), b r ∂ρ) :=
      integral_prod_mul (μ := ν) (ν := ρ) (fun ω : S => f (ω:E)) b
    _ = _ := by rw [hb]

end TuranConvex
