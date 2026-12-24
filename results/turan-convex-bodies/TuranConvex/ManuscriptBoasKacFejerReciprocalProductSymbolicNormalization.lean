module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TuranConvex.ManuscriptFejerPolynomialUnitCircleNonroot
import TuranConvex.ManuscriptBoasKacFejerSymbolicRealNormalization

open Polynomial
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_fejer_reflected_conjugate_eval_on_unit_circle
    (n : ℕ) (q : ℂ[X]) (hdeg : q.natDegree ≤ n)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ((q.reflect n).map (starRingEnd ℂ)).eval z * (z⁻¹)^n = conj (q.eval z) := by
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h,norm_zero] at hz
    exact zero_ne_one hz
  have hConj : conj z = z⁻¹ := by
    apply mul_left_cancel₀ hz₀
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hz₀]
  let _ : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz₀)
  have H := eval₂_reflect_mul_pow (starRingEnd ℂ) (z⁻¹) n q hdeg
  rw [invOf_eq_inv, inv_inv, eval₂_eq_eval_map, eval₂_eq_eval_map] at H
  have hRight : (q.map (starRingEnd ℂ)).eval (z⁻¹) = conj (q.eval z) := by
    rw [← hConj]
    exact eval_map_apply (p := q) (starRingEnd ℂ) z
  exact H.trans hRight

public theorem manuscript_fejer_normalize_actual_reciprocal_polynomial_product_symbolically
    (n : ℕ) (Q q : ℂ[X]) (lam : ℂ) (hQ₀ : Q ≠ 0) (hdeg : q.natDegree ≤ n)
    (hProd : Q = C lam * (q * (q.reflect n).map (starRingEnd ℂ)))
    (hReal : ∀ z : ℂ, ‖z‖ = 1 → (Q.eval z * (z⁻¹)^n).im = 0)
    (hPos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (Q.eval z * (z⁻¹)^n).re) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ Q = p * (p.reflect n).map (starRingEnd ℂ) ∧
      ∀ z : ℂ, ‖z‖ = 1 → Q.eval z * (z⁻¹)^n = (Complex.normSq (p.eval z) : ℂ) := by
  have hq₀ : q ≠ 0 := by
    intro h
    apply hQ₀
    rw [hProd, h, zero_mul, mul_zero]
  have hlam₀ : lam ≠ 0 := by
    intro h
    apply hQ₀
    rw [hProd,h,map_zero,zero_mul]
  have H (z : ℂ) (hz : ‖z‖ = 1) :
      Q.eval z * (z⁻¹)^n = lam * (Complex.normSq (q.eval z) : ℂ) := by
    rw [hProd, eval_mul, eval_mul, eval_C, mul_assoc, mul_assoc,
      manuscript_fejer_reflected_conjugate_eval_on_unit_circle n q hdeg z hz,
      Complex.mul_conj]
  obtain ⟨z₀,hUnit,hNE⟩ := manuscript_fejer_polynomial_has_unit_circle_nonroot q hq₀
  have hN : 0 < Complex.normSq (q.eval z₀) := Complex.normSq_pos.mpr hNE
  have hi := hReal z₀ hUnit
  rw [H z₀ hUnit, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hi
  have hIm : lam.im = 0 := (mul_eq_zero.mp hi).resolve_right hN.ne'
  have hlam : lam = (lam.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm
    (hIm.trans (Complex.ofReal_im _).symm)
  have hp := hPos z₀ hUnit
  rw [H z₀ hUnit, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hp
  have hlamp : 0 < lam.re := by
    have hn : 0 ≤ lam.re := nonneg_of_mul_nonneg_left hp hN
    refine lt_of_le_of_ne hn ?_
    intro he
    exact hlam₀ (hlam.trans (by rw [← he, Complex.ofReal_zero]))
  let p := C ((Real.sqrt lam.re : ℝ) : ℂ) * q
  have hs₀ : (↑(Real.sqrt lam.re) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlamp).ne'
  refine ⟨p,?_,?_,?_⟩
  · change (C ((Real.sqrt lam.re : ℝ) : ℂ) * q).natDegree ≤ n
    rwa [natDegree_C_mul hs₀]
  · exact manuscript_fejer_actual_sqrt_normalizes_symbolic_factor n Q q lam.re hlamp.le
      (hProd.trans (congrArg (fun c : ℂ => C c * (q * (q.reflect n).map (starRingEnd ℂ))) hlam))
  · intro z hz
    rw [H z hz,hlam]
    change (↑lam.re : ℂ) * (Complex.normSq (q.eval z) : ℂ) =
      (Complex.normSq ((C ((Real.sqrt lam.re : ℝ) : ℂ) * q).eval z) : ℂ)
    rw [eval_mul, eval_C, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hlamp.le,
      Complex.ofReal_mul]

end TuranConvex
