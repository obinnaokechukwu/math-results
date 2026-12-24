module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationZonalKernelCapConcentration
import TuranConvex.CompareShapeVariationZonalKernelChordalBounds

public section
open MeasureTheory Set Metric

namespace TuranConvex

/-- Quantitative continuous-function error for the exact normalized zonal
polynomial, with the true measured cap denominator. -/
theorem compareShapeVariation_zonalKernel_normalizedC0Error
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (σ : Measure (sphere (0:E) 1))
    [IsProbabilityMeasure σ] [Measure.IsOpenPosMeasure σ]
    (x : sphere (0:E) 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ)
    (f : sphere (0:E) 1 → ℝ) (hf : Continuous f) (M η : ℝ)
    (hM0 : 0 ≤ M) (hη0 : 0 ≤ η) (hM : ∀ y, |f y| ≤ M)
    (hlocal : ∀ y ∈ ball x δ, |f y-f x| ≤ η) :
    let K := fun y : sphere (0:E) 1 => ((1+inner ℝ (x:E) (y:E))/2)^n
    let Z := ∫ y, K y ∂σ
    |(∫ y, K y*f y ∂σ)/Z-f x| ≤
      η + 2*M*(((1-δ^2/4)/(1-δ^2/16))^n / σ.real (ball x (δ/2))) := by
  let K := fun y : sphere (0:E) 1 => ((1+inner ℝ (x:E) (y:E))/2)^n
  let Z := ∫ y, K y ∂σ
  let B := ball x δ
  let F := fun y => K y*(f y-f x)
  let cap := ((1-δ^2/4)/(1-δ^2/16))^n / σ.real (ball x (δ/2))
  change |(∫ y, K y*f y ∂σ)/Z-f x| ≤ η + 2*M*cap
  have hK : Continuous K :=
    ((continuous_const.add (continuous_const.inner continuous_subtypeVal)).div_const _).pow _
  have hF : Continuous F := hK.mul (hf.sub continuous_const)
  let T := sphere (0:E) 1
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hKi : Integrable K σ := hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace K)
  have hFi : Integrable F σ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hKfi : Integrable (fun y => K y*f y) σ :=
    (hK.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg (y : sphere (0:E) 1) : 0 ≤ K y :=
    (compareShapeVariation_zonalKernel_chordalBounds x y δ hδ hδ1 n).1
  have hcap := compareShapeVariation_zonalKernel_capConcentration σ x δ hδ hδ1 n
  have hZ : 0 < Z := hcap.1
  have hRatio : (∫ y in Bᶜ, K y ∂σ)/Z ≤ cap := hcap.2
  have hfx : |f x| ≤ M := hM x
  have hAll (y : sphere (0:E) 1) : |f y-f x| ≤ 2*M := by
    have h : |f y-f x| ≤ |f y|+|f x| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (f y) (-f x)
    rw [two_mul]
    exact h.trans (add_le_add (hM y) hfx)
  have habs (y : sphere (0:E) 1) : ‖F y‖ = K y * |f y-f x| := by
    change ‖K y*(f y-f x)‖ = _
    rw [norm_mul,Real.norm_eq_abs (K y),abs_of_nonneg (hnonneg y),Real.norm_eq_abs (f y-f x)]
  have hInside : (∫ y in B, ‖F y‖ ∂σ) ≤ η*Z := by
    calc
      _ ≤ ∫ y in B, η*K y ∂σ := by
        apply setIntegral_mono_on hFi.norm.integrableOn
          (hKi.const_mul η).integrableOn measurableSet_ball
        intro y hy
        rw [habs,mul_comm η]
        exact mul_le_mul_of_nonneg_left (hlocal y hy) (hnonneg y)
      _ = η*(∫ y in B, K y ∂σ) := integral_const_mul _ _
      _ ≤ η*Z := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hKi (Filter.Eventually.of_forall hnonneg)) hη0
  have hOutside : (∫ y in Bᶜ, ‖F y‖ ∂σ) ≤ (2*M)*(∫ y in Bᶜ, K y ∂σ) := by
    calc
      _ ≤ ∫ y in Bᶜ, (2*M)*K y ∂σ := by
        apply setIntegral_mono_on hFi.norm.integrableOn
          (hKi.const_mul (2*M)).integrableOn measurableSet_ball.compl
        intro y _
        rw [habs,mul_comm (2*M)]
        exact mul_le_mul_of_nonneg_left (hAll y) (hnonneg y)
      _ = _ := integral_const_mul _ _
  have hI : |∫ y, F y ∂σ| ≤ η*Z+(2*M)*(∫ y in Bᶜ, K y ∂σ) := by
    calc
      _ ≤ ∫ y, ‖F y‖ ∂σ := norm_integral_le_integral_norm F
      _ = (∫ y in B, ‖F y‖ ∂σ) + ∫ y in Bᶜ, ‖F y‖ ∂σ :=
        (integral_add_compl measurableSet_ball hFi.norm).symm
      _ ≤ _ := add_le_add hInside hOutside
  have hDiff : (∫ y, K y*f y ∂σ)/Z-f x = (∫ y, F y ∂σ)/Z := by
    apply (eq_div_iff hZ.ne').2
    rw [sub_mul,div_mul_cancel₀ _ hZ.ne']
    change (∫ y, K y*f y ∂σ) - f x*Z = ∫ y, K y*(f y-f x) ∂σ
    simp_rw [mul_sub]
    rw [integral_sub hKfi (hKi.mul_const (f x)),integral_mul_const,mul_comm (f x) Z]
  rw [hDiff,abs_div,abs_of_pos hZ]
  calc
    _ ≤ (η*Z+(2*M)*(∫ y in Bᶜ, K y ∂σ))/Z := div_le_div_of_nonneg_right hI hZ.le
    _ = η+2*M*((∫ y in Bᶜ, K y ∂σ)/Z) := by
      rw [add_div,mul_div_cancel_right₀ _ hZ.ne',mul_div_assoc]
    _ ≤ _ := add_le_add (le_refl η) (mul_le_mul_of_nonneg_left hRatio (mul_nonneg zero_le_two hM0))

end TuranConvex
