module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
import TuranConvex.ManuscriptBoasKacFourierCharacterQuadratic
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_projected_inverse_fourier_nonnegative_toeplitz
    (φ : ℝ → ℂ) (W : ℝ → ℝ) (hW₁ : Integrable W) (hW : ∀ t, 0 ≤ W t)
    (c : ℝ) (hc : 0 ≤ c)
    (hInv : ∀ s : ℝ, φ s = (c : ℂ) *
      ∫ t : ℝ, Complex.exp ((t*s : ℝ) * Complex.I) * (W t : ℂ))
    (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ) :
    0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re := by
  let E (u t : ℝ) := Complex.exp ((t*u : ℝ) * Complex.I)
  let Q (i j : Fin N) (t : ℝ) := (v i * conj (v j)) * E (s i - s j) t * (W t : ℂ)
  have hE (u : ℝ) : Continuous (E u) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hWc : Integrable (fun t : ℝ => (W t : ℂ)) := hW₁.ofReal
  have hMul (u : ℝ) : Integrable (fun t : ℝ => E u t * (W t : ℂ)) := by
    refine hWc.norm.mono' ((hE u).aestronglyMeasurable.mul hWc.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun t => by
      change ‖Complex.exp ((t*u : ℝ) * Complex.I) * (W t : ℂ)‖ ≤ ‖(W t : ℂ)‖
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl])
  have hQ (i j : Fin N) : Integrable (Q i j) := by
    simpa only [Q, mul_assoc] using (hMul (s i - s j)).const_mul (v i * conj (v j))
  let B (t : ℝ) := ∑ i : Fin N, ∑ j : Fin N, Q i j t
  have hBi (i : Fin N) : Integrable (fun t : ℝ => ∑ j : Fin N, Q i j t) :=
    integrable_finsetSum _ (fun j _ => hQ i j)
  have hB : Integrable B := integrable_finsetSum _ (fun i _ => hBi i)
  have hI : (∫ t : ℝ, B t) = ∑ i : Fin N, ∑ j : Fin N, ∫ t : ℝ, Q i j t := by
    change (∫ t : ℝ, ∑ i : Fin N, ∑ j : Fin N, Q i j t) = _
    rw [integral_finsetSum _ (fun i _ => hBi i)]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hQ i j))
  have hterm (i j : Fin N) :
      v i * conj (v j) * φ (s i - s j) = (c : ℂ) * ∫ t : ℝ, Q i j t := by
    have hJ : (∫ t : ℝ, Q i j t) = (v i * conj (v j)) *
        ∫ t : ℝ, E (s i - s j) t * (W t : ℂ) := by
      simpa only [Q, mul_assoc] using integral_const_mul (v i * conj (v j))
        (fun t : ℝ => E (s i - s j) t * (W t : ℂ))
    rw [hJ, hInv]
    change v i * conj (v j) * ((c : ℂ) * (∫ t : ℝ, E (s i - s j) t * (W t : ℂ))) =
      (c : ℂ) * (v i * conj (v j) * (∫ t : ℝ, E (s i - s j) t * (W t : ℂ)))
    ring
  have hSum : (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)) =
      (c : ℂ) * ∫ t : ℝ, B t := by
    rw [hI]
    simp_rw [hterm, Finset.mul_sum]
  have hPoint (t : ℝ) : 0 ≤ (B t).re := by
    change 0 ≤ (∑ i : Fin N, ∑ j : Fin N,
      (v i * conj (v j)) * Complex.exp ((t*(s i - s j) : ℝ) * Complex.I) * (W t : ℂ)).re
    have h : (∑ i : Fin N, ∑ j : Fin N,
        v i * conj (v j) * Complex.exp ((t*(s i - s j) : ℝ) * Complex.I)) =
        (Complex.normSq (∑ i : Fin N, v i * Complex.exp ((t*s i : ℝ) * Complex.I)) : ℂ) :=
      manuscript_boaskac_line_fourier_character_quadratic N s v t
    have H (i : Fin N) :
        (∑ j : Fin N, v i * conj (v j) *
          Complex.exp ((t*(s i - s j) : ℝ) * Complex.I) * (W t : ℂ)) =
        (∑ j : Fin N, v i * conj (v j) *
          Complex.exp ((t*(s i - s j) : ℝ) * Complex.I)) * (W t : ℂ) :=
      (Finset.sum_mul _ _ _).symm
    simp_rw [H, ← Finset.sum_mul, h, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Complex.normSq_nonneg _) (hW t)
  have hre : (∫ t : ℝ, B t).re = ∫ t : ℝ, (B t).re := (integral_re hB).symm
  rw [hSum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  exact mul_nonneg hc (integral_nonneg hPoint)

end TuranConvex
