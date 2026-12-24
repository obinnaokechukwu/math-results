module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_scalar_compact_carrier_reproducing_fourier
    (r k χ : ℝ → ℂ) (hr : Integrable r) (hk : Integrable k)
    (hχ : ∀ x : ℝ, χ x = ∫ y : ℝ, k y * Complex.exp ((y*x : ℝ) * Complex.I))
    (hflat : ∀ x ∈ Function.support r, χ x = 1) (t : ℝ) :
    (∫ y : ℝ, manuscript_scalar_negative_fourier r (t-y) * k y) =
      manuscript_scalar_negative_fourier r t := by
  let E (x : ℝ) := Complex.exp ((-(x*t) : ℝ) * Complex.I)
  let P (x y : ℝ) := Complex.exp ((y*x : ℝ) * Complex.I)
  let J (x y : ℝ) := (r x * k y) * (E x * P x y)
  have hP : Continuous (fun p : ℝ × ℝ => E p.1 * P p.1 p.2) := by
    unfold E P
    fun_prop
  have hN (p : ℝ × ℝ) : ‖E p.1 * P p.1 p.2‖ = 1 := by
    unfold E P
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hMeas : AEStronglyMeasurable (Function.uncurry J)
      ((volume : Measure ℝ).prod volume) := by
    have H := (hr.mul_prod hk).aestronglyMeasurable.mul hP.aestronglyMeasurable
    exact H
  have hJ : Integrable (Function.uncurry J) ((volume : Measure ℝ).prod volume) := by
    refine (hr.norm.mul_prod hk.norm).mono' hMeas (ae_of_all _ fun p => ?_)
    change ‖(r p.1 * k p.2) * (E p.1 * P p.1 p.2)‖ ≤ ‖r p.1‖ * ‖k p.2‖
    rw [norm_mul, hN p, mul_one, norm_mul]
  have hLeft (y : ℝ) :
      manuscript_scalar_negative_fourier r (t-y) * k y = ∫ x : ℝ, J x y := by
    change (∫ x : ℝ, r x * Complex.exp ((-(x*(t-y)) : ℝ) * Complex.I)) * k y =
      ∫ x : ℝ, J x y
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hp : Complex.exp ((-(x*(t-y)) : ℝ) * Complex.I) = E x * P x y := by
      unfold E P
      rw [← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    change (r x * _) * k y = (r x*k y) * (E x * P x y)
    rw [hp]
    ring
  have hRight (x : ℝ) : (∫ y : ℝ, J x y) = r x * E x := by
    have hA : (∫ y : ℝ, J x y) = (r x * E x) * (∫ y : ℝ, k y * P x y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change (r x*k y) * (E x * P x y) = (r x * E x) * (k y * P x y)
      ring
    have hB : (∫ y : ℝ, k y * P x y) = χ x := (hχ x).symm
    rw [hA,hB]
    by_cases hx : x ∈ Function.support r
    · rw [hflat x hx,mul_one]
    · have h0 : r x = 0 := by
        by_contra H
        exact hx (Function.mem_support.mpr H)
      simp only [h0,zero_mul]
  calc
    (∫ y : ℝ, manuscript_scalar_negative_fourier r (t-y) * k y) =
        (∫ y : ℝ, ∫ x : ℝ, J x y) := integral_congr_ae (ae_of_all _ hLeft)
    _ = (∫ x : ℝ, ∫ y : ℝ, J x y) := (integral_integral_swap hJ).symm
    _ = manuscript_scalar_negative_fourier r t := integral_congr_ae (ae_of_all _ hRight)

end TuranConvex
