module
public import TuranConvex.ManuscriptPwsFiniteRectangle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_horizontal_shift_of_vanishing_sides
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (hD : Continuous D)
    (t : ℝ)
    (h0 : Integrable (fun x : ℝ => F (x : ℂ)))
    (ht : Integrable (fun x : ℝ => F ((x : ℂ) + (t : ℂ) * Complex.I)))
    (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hside : ∀ (n : ℕ) (y : ℝ), y ∈ uIoc 0 t →
      ‖F ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B n ∧
      ‖F (-(n : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B n) :
    (∫ x : ℝ, F ((x : ℂ) + (t : ℂ) * Complex.I)) = ∫ x : ℝ, F (x : ℂ) := by
  let V (n : ℕ) := ∫ y in (0 : ℝ)..t,
    (F ((n : ℂ) + (y : ℂ) * Complex.I) -
      F (-(n : ℂ) + (y : ℂ) * Complex.I)) * Complex.I
  have hV : Tendsto V atTop (𝓝 0) := by
    have hBt : Tendsto (fun n => (B n + B n) * |t|) atTop (𝓝 0) := by
      simpa only [zero_add, zero_mul] using (hB.add hB).mul_const |t|
    refine squeeze_zero_norm ?_ hBt
    intro n
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := B n + B n) (f := fun y =>
        (F ((n : ℂ) + (y : ℂ) * Complex.I) -
          F (-(n : ℂ) + (y : ℂ) * Complex.I)) * Complex.I) (fun x hx => by
        have hh := hside n x hx
        rw [norm_mul, Complex.norm_I, mul_one]
        exact (norm_sub_le _ _).trans (add_le_add hh.1 hh.2))
    simpa only [V, sub_zero] using H
  have hi (f : ℝ → ℂ) (hf : Integrable f) :
      Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), f x)
        atTop (𝓝 (∫ x, f x)) := by
    let S (n : ℕ) := Ioc (-(n : ℝ)) (n : ℝ)
    have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc
    have ha := tendsto_integral_of_dominated_convergence
      (F := fun n => (S n).indicator f) (f := f) (fun x => ‖f x‖)
      (fun n => hf.aestronglyMeasurable.indicator (hm n)) hf.norm
      (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) ?_
    · refine ha.congr (fun n => ?_)
      rw [integral_indicator (hm n)]
      rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n))]
    · refine ae_of_all _ fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnx : |x| < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      have hxs : x ∈ S n :=
        ⟨(abs_lt.mp hnx).1, (abs_lt.mp hnx).2.le⟩
      exact (indicator_of_mem hxs f).symm
  have hlim₀ := hi _ h0
  have hlimt := hi _ ht
  have heq (n : ℕ) :
      (∫ x in (-(n : ℝ))..(n : ℝ), F ((x : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ x in (-(n : ℝ))..(n : ℝ), F (x : ℂ)) = V n := by
    simpa only [V, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_zero,
      zero_mul, add_zero] using
      manuscript_finite_rectangle_of_complex_derivative F D hF hD (-(n : ℝ)) (n : ℝ) 0 t
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hlimt.sub hlim₀).congr heq) hV)

end TuranConvex
