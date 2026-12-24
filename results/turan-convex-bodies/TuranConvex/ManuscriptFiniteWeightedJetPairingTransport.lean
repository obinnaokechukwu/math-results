module
public import TuranConvex.ManuscriptInverseSupportPowerModulus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TuranConvex

/-- The exact finite, signed pairing transport at comparison line 827.
Coefficients and unscaled even jets are the SAME functions on both sides;
the only changed factors are the two physical support functions. -/
public theorem manuscript_finite_weighted_jet_pairing_transport
    {X : Type*} [MeasurableSpace X] (σ : Measure X) [IsProbabilityMeasure σ]
    (D r : ℕ) (hK hL : X → ℝ) (a m : Fin (r+1) → X → ℝ)
    (A B δ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmK : Measurable hK) (hmL : Measurable hL)
    (haMeas : ∀ j, Measurable (a j)) (hmMeas : ∀ j, Measurable (m j))
    (lowerK : ∀ x, (1/2 : ℝ) ≤ hK x) (lowerL : ∀ x, (1/2 : ℝ) ≤ hL x)
    (hgap : ∀ x, |hK x-hL x| ≤ δ)
    (ha : ∀ j x, |a j x| ≤ A) (hm : ∀ j x, |m j x| ≤ B) :
    let P := fun (h : X → ℝ) x =>
      ∑ j : Fin (r+1), (a j x * m j x) * ((h x)^(2*j.val))⁻¹
    let ω := fun h : X → ℝ => σ.withDensity (fun x => ↑(Real.toNNReal (((h x)^D)⁻¹)))
    let C := ∑ j : Fin (r+1), (4 : ℝ) * (↑(D + 2*j.val) : ℝ) * 2^((D+2*j.val)-1)
    Integrable (P hK) (ω hK) ∧ Integrable (P hL) (ω hL) ∧
      |(∫ x, P hK x ∂ω hK) - ∫ x, P hL x ∂ω hL| ≤ A*B*δ*C := by
  intro P ω C
  let k := fun j : Fin (r+1) => D+2*j.val
  let c := fun j : Fin (r+1) => (4 : ℝ) * (k j : ℝ) * 2^((k j)-1)
  let Q := fun (h : X → ℝ) x =>
    ∑ j : Fin (r+1), (a j x * m j x) * ((h x)^(k j))⁻¹
  have hc (j : Fin (r+1)) : 0 ≤ c j :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  have haM (j : Fin (r+1)) (x : X) : |a j x * m j x| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul (ha j x) (hm j x) (abs_nonneg _) hA
  have hpow (b : ℝ) (hb : (1/2 : ℝ) ≤ b) (n : ℕ) : |(b^n)⁻¹| ≤ 2^n := by
    have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb
    have hi : b⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/2) hb).trans_eq (by norm_num)
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le _)), ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi _
  have hQI (h : X → ℝ) (hM : Measurable h) (hlo : ∀ x, (1/2 : ℝ) ≤ h x) :
      Integrable (Q h) σ := by
    have hqM : Measurable (Q h) :=
      Finset.measurable_sum _ (fun j _ =>
        ((haMeas j).mul (hmMeas j)).mul ((hM.pow_const (k j)).inv))
    refine (integrable_const (∑ j : Fin (r+1), A*B*2^(k j))).mono' hqM.aestronglyMeasurable
      (ae_of_all σ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_mul (haM j x) (hpow (h x) (hlo x) _) (abs_nonneg _) (mul_nonneg hA hB)
  have hId (h : X → ℝ) (hlo : ∀ x, (1/2 : ℝ) ≤ h x) (x : X) :
      Real.toNNReal (((h x)^D)⁻¹) • P h x = Q h x := by
    have hh : 0 < h x := lt_of_lt_of_le (by norm_num) (hlo x)
    change ((Real.toNNReal (((h x)^D)⁻¹) : ℝ≥0) : ℝ) *
       (∑ j : Fin (r+1), (a j x * m j x) * ((h x)^(2*j.val))⁻¹) = _
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg hh.le _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = (a j x * m j x) * ((h x)^(D+2*j.val))⁻¹
    rw [pow_add, mul_inv]
    exact mul_left_comm ((h x)^D)⁻¹ (a j x*m j x) ((h x)^(2*j.val))⁻¹
  have hmeasure (h : X → ℝ) (hM : Measurable h) (hlo : ∀ x, (1/2 : ℝ) ≤ h x) :
      Integrable (P h) (ω h) ∧ (∫ x, P h x ∂ω h) = ∫ x, Q h x ∂σ := by
    have hf : Measurable (fun x => Real.toNNReal (((h x)^D)⁻¹)) :=
      ((hM.pow_const D).inv).real_toNNReal
    refine ⟨?_,?_⟩
    · apply (integrable_withDensity_iff_integrable_smul hf).mpr
      exact (hQI h hM hlo).congr (ae_of_all σ fun x => (hId h hlo x).symm)
    · rw [show ω h = σ.withDensity (fun x => ↑(Real.toNNReal (((h x)^D)⁻¹))) from rfl,
        integral_withDensity_eq_integral_smul hf]
      exact integral_congr_ae (ae_of_all σ (hId h hlo))
  have K := hmeasure hK hmK lowerK
  have L := hmeasure hL hmL lowerL
  refine ⟨K.1,L.1,?_⟩
  rw [K.2,L.2,← integral_sub (hQI hK hmK lowerK) (hQI hL hmL lowerL)]
  have hPoint (x : X) : |Q hK x-Q hL x| ≤ A*B*δ*C := by
    have hsum : Q hK x-Q hL x =
        ∑ j : Fin (r+1), (a j x*m j x)*(((hK x)^(k j))⁻¹-((hL x)^(k j))⁻¹) := by
      simp only [Q, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    change _ ≤ A*B*δ * ∑ j : Fin (r+1), c j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hw :
        |((hK x)^(k j))⁻¹-((hL x)^(k j))⁻¹| ≤ c j*δ :=
      (manuscript_inverse_support_power_difference_le (k j) (hK x) (hL x)
        (lowerK x) (lowerL x)).trans (mul_le_mul_of_nonneg_left (hgap x) (hc j))
    rw [abs_mul]
    exact (mul_le_mul (haM j x) hw (abs_nonneg _) (mul_nonneg hA hB)).trans_eq (by ring)
  refine abs_integral_le_integral_abs.trans ?_
  have H := integral_mono ((hQI hK hmK lowerK).sub (hQI hL hmL lowerL)).abs
    (integrable_const (A*B*δ*C)) hPoint
  simpa only [Pi.sub_apply, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using H

end TuranConvex
