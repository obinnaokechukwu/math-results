module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TuranConvex.ManuscriptBoasKacActualMeshStepDensity
import Mathlib.Tactic.Ring
import TuranConvex.ManuscriptBoasKacActualFiniteStepTransform

open Polynomial MeasureTheory
open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def manuscript_boaskac_cell_window_factor (r : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, Complex.exp ((-(u*r) : ℝ) * Complex.I)

public theorem manuscript_boaskac_actual_mesh_step_transform_squared
    (m : ℕ) (hm : 0 < m) (p : ℂ[X]) (hd : p.natDegree < m) (t : ℝ) :
    let δ := manuscript_boaskac_mesh m
    let z := Complex.exp ((-(δ*t) : ℝ) * Complex.I)
    ‖∫ s : ℝ, manuscript_boaskac_step_density m p.coeff s *
        Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 =
      δ * ‖manuscript_boaskac_cell_window_factor (δ*t)‖^2 * Complex.normSq (p.eval z) := by
  intro δ z
  let β (j : ℕ) : ℝ := -1+(j : ℝ)*δ
  let b (j : ℕ) : ℂ := ((Real.sqrt δ : ℝ) : ℂ)⁻¹ * p.coeff j
  let J := manuscript_boaskac_cell_window_factor (δ*t)
  let E := Complex.exp ((t : ℂ)*Complex.I)
  have hδ : 0 < δ := div_pos zero_lt_two (Nat.cast_pos.mpr hm)
  have hS : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hScale : (((Real.sqrt δ : ℝ) : ℂ)⁻¹ * (δ : ℂ)) = (Real.sqrt δ : ℝ) := by
    have hR : (Real.sqrt δ)⁻¹ * δ = Real.sqrt δ := by
      calc
        _ = (Real.sqrt δ)⁻¹ * (Real.sqrt δ * Real.sqrt δ) := by rw [Real.mul_self_sqrt hδ.le]
        _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hS.ne',one_mul]
    exact_mod_cast hR
  have hPhase (j : ℕ) :
      Complex.exp ((-(β j*t) : ℝ) * Complex.I) = E * z^j := by
    have H : ((↑(-(β j*t)) : ℂ) * Complex.I) =
         (t : ℂ)*Complex.I + (j : ℂ)*((↑(-(δ*t)) : ℂ)*Complex.I) := by
      dsimp only [β]
      push_cast
      ring
    rw [H,Complex.exp_add,Complex.exp_natCast_mul]
  have hSum : (∫ s : ℝ, manuscript_boaskac_step_density m p.coeff s *
        Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
      ((Real.sqrt δ : ℝ) : ℂ) * E * J * p.eval z := by
    have H := manuscript_boaskac_finite_step_transform_unnormalized m β δ hδ b t
    calc
      _ = ∑ j ∈ Finset.range m, b j * (δ : ℂ) *
            Complex.exp ((-(β j*t) : ℝ) * Complex.I) * J := H
      _ = ∑ j ∈ Finset.range m, ((Real.sqrt δ : ℝ) : ℂ) * E * J * (p.coeff j * z^j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hPhase]
        change ((↑(Real.sqrt δ) : ℂ)⁻¹ * p.coeff j) * (δ : ℂ) * (E * z^j) * J =
          (↑(Real.sqrt δ) : ℂ) * E * J * (p.coeff j * z^j)
        calc
          _ = ((↑(Real.sqrt δ) : ℂ)⁻¹ * (δ : ℂ)) * E * J * (p.coeff j * z^j) := by ac_rfl
          _ = _ := by rw [hScale]
      _ = _ := by rw [← Finset.mul_sum, ← Polynomial.eval_eq_sum_range' hd]
  have hEN : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  rw [hSum, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hEN, mul_one, mul_pow, mul_pow,
    Real.sq_sqrt hδ.le, Complex.normSq_eq_norm_sq]

end TuranConvex
