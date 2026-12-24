module
public import TuranConvex.FiniteMinorant
import all TuranConvex.FiniteMinorant
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
public section
open Filter
open scoped Topology
namespace TuranConvex

/-- Global bounds on the actual finite cosine model and determinant minorant. -/
theorem determinantModel_minorant_abs_le {d n : ℕ} (p : Fin n → Ambient d)
    (a η : Fin n → ℝ) (i₀ i₁ : Fin n) (ξ : Ambient d) :
    |determinantModel p a η ξ| ≤ ∑ i, |a i| ∧
    |determinantMinorant p a η i₀ i₁ ξ| ≤ (∑ i, |a i|)^2 + min ((a i₀)^2) ((a i₁)^2)/2 := by
  classical
  let b i := a i * Real.cos (determinantPhase p η i ξ)
  have hb i : |b i| ≤ |a i| := by
    rw [show |b i| = |a i| * |Real.cos (determinantPhase p η i ξ)| by simp [b]]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  constructor
  · exact (Finset.abs_sum_le_sum_abs b _).trans (Finset.sum_le_sum fun i _ ↦ hb i)
  · let γ := min ((a i₀)^2) ((a i₁)^2)/2
    have hγ : 0 ≤ γ := by dsimp [γ]; positivity
    have hh : |∑ i, ∑ j ∈ Finset.univ.erase i, b i * b j| ≤ (∑ i, |a i|)^2 := by
      rw [sq, Fintype.sum_mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have H : ∑ j ∈ Finset.univ.erase i, |b i * b j| ≤ ∑ j ∈ Finset.univ.erase i, |a i| * |a j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hb i) (hb j) (abs_nonneg _) (abs_nonneg _)
      exact H.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hs (x : ℝ) : |γ * (Real.sin x)^2| ≤ γ := by
      rw [abs_of_nonneg (mul_nonneg hγ (sq_nonneg _))]
      have hs := Real.sin_sq_add_cos_sq x
      exact (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.cos x)] : (Real.sin x)^2 ≤ 1) hγ).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (add_le_add hh (hs _))

/-- Local Fourier control suffices for the sign of the unscaled correction at every frequency. -/
theorem corrected_indicator_spectrum_nonneg {d n : ℕ} (K : Set (Ambient d))
    (p : Fin n → Ambient d) (a η : Fin n → ℝ) (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁)
    (e : Ambient d) (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (W : Ambient d → ℝ) (hW : ∀ u, 0 ≤ W u ∧ W u ≤ 1)
    (hmodel : BoundedWindowModel K p a η e α) :
    ∀ᶠ L : ℝ in atTop, ∀ ξ : Ambient d,
      0 ≤ ‖angularFourier (bodyIndicator K) ξ‖^2 +
        L^(-2*α) * W (ξ-L • e) *
          (δ*(1+‖ξ-L • e‖^2)-determinantMinorant p a η i₀ i₁ ξ) := by
  let S := ∑ i, |a i|
  let C := S^2 + min ((a i₀)^2) ((a i₁)^2)/2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let R := C/δ+1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hC hδ.le]
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRC : C ≤ δ*R^2 := by
    have h := div_mul_cancel₀ C hδ.ne'
    have h₁ : C ≤ δ*R := by dsimp [R]; nlinarith
    nlinarith [mul_nonneg hδ.le (mul_nonneg hR.le (sub_nonneg.mpr hR1))]
  let ε := δ/(2*(1+S))
  have hden : 0 < 2*(1+S) := by linarith
  have hε : 0 < ε := div_pos hδ hden
  have hεS : ε*(2*S) ≤ δ := by
    calc
      _ ≤ ε*(2*(1+S)) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ hden.ne'
  filter_upwards [hmodel R hR ε hε, Filter.Ioi_mem_atTop (1:ℝ)] with L hL hLlarge
  have hL1 : 1 ≤ L := le_of_lt hLlarge
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  intro ξ
  let u := ξ-L • e
  let P := determinantModel p a η ξ
  let Q := determinantMinorant p a η i₀ i₁ ξ
  let F := ((L^α : ℝ) : ℂ) * angularFourier (bodyIndicator K) ξ
  have hb := determinantModel_minorant_abs_le p a η i₀ i₁ ξ
  have hP : |P| ≤ S := hb.1
  have hQ : Q ≤ C := (le_abs_self Q).trans hb.2
  have hQP : Q ≤ P^2 := determinantMinorant_le_model_sq p a η i₀ i₁ hne ξ
  have hW₀ := (hW u).1
  have hW₁ := (hW u).2
  have H : 0 ≤ ‖F‖^2 + W u * (δ*(1+‖u‖^2)-Q) := by
    by_cases hu : ‖u‖ ≤ R
    · have hclose := hL u hu
      have he : L • e + u = ξ := by dsimp [u]; abel
      rw [he] at hclose
      change ‖F - (P : ℂ)‖ < ε at hclose
      have hd : |P| - ‖F‖ ≤ ε := by
        have hd' := norm_sub_norm_le (P : ℂ) F
        rw [Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at hd'
        exact hd'.trans hclose.le
      have hs : P^2 ≤ ‖F‖^2 + δ := by
        by_cases hp : |P| ≤ ‖F‖
        · nlinarith [sq_le_sq' (by linarith [abs_nonneg P] : -‖F‖ ≤ |P|) hp, sq_abs P]
        · have hpos : 0 ≤ |P|-‖F‖ := by linarith [not_le.mp hp]
          have hprod := mul_le_mul hd (by linarith [not_le.mp hp] : |P|+‖F‖ ≤ 2*S)
            (by positivity : 0 ≤ |P|+‖F‖) hε.le
          nlinarith [sq_abs P]
      have hbr : 0 ≤ ‖F‖^2 + δ*(1+‖u‖^2)-Q := by nlinarith [mul_nonneg hδ.le (sq_nonneg ‖u‖)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hW₁) (sq_nonneg ‖F‖),mul_nonneg hW₀ hbr]
    · have hum : R ≤ ‖u‖ := le_of_lt (lt_of_not_ge hu)
      have hsq : R^2 ≤ ‖u‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hum) (by linarith [norm_nonneg u] : 0 ≤ ‖u‖+R)]
      have hb' : 0 ≤ δ*(1+‖u‖^2)-Q := by nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hW₀ hb')
  have hr : L^(-2*α) = ((L^α)^2)⁻¹ := by
    rw [show -2*α = -(α*2) by ring,Real.rpow_neg hLpos.le,Real.rpow_mul hLpos.le,Real.rpow_two]
  have hpow : 0 < L^α := zero_lt_one.trans_le (Real.one_le_rpow hL1 hα.le)
  have hnorm : ‖F‖^2 = (L^α)^2 * ‖angularFourier (bodyIndicator K) ξ‖^2 := by
    simp [F,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpow,mul_pow]
  rw [hnorm] at H
  rw [hr]
  apply (nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hpow))
  change 0 ≤ (L^α)^2 * (‖angularFourier (bodyIndicator K) ξ‖^2 + ((L^α)^2)⁻¹ * W u * _)
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hpow.ne'), one_mul]
  exact H
end TuranConvex
