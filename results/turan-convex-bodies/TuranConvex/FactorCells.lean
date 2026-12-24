module
public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open MeasureTheory
namespace TuranConvex
private theorem factorCellInterval_measurable (n : ℕ) (j : Fin (2 * n)) :
    MeasurableSet (factorCellInterval n j) :=
  measurableSet_Ioc

private theorem factorCellInterval_finite (n : ℕ) (j : Fin (2 * n)) :
    volume (factorCellInterval n j) ≠ ⊤ := by
  rw [factorCellInterval, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private theorem factorCellInterval_subset (n : ℕ) (hn : 0 < n) (j : Fin (2 * n)) :
    factorCellInterval n j ⊆ Set.Icc (-1 : ℝ) 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hjN : j.val + 1 ≤ 2 * n := by omega
  have hjR : (j.val : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hjN
  intro x hx
  change -1 + (j.val : ℝ) / (n : ℝ) < x ∧
    x ≤ -1 + ((j.val : ℝ) + 1) / (n : ℝ) at hx
  have hleft : 0 ≤ (j.val : ℝ) / (n : ℝ) := by positivity
  have hright : ((j.val : ℝ) + 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ hnR).2 hjR
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem factorCellInterval_not_mem_of_lt (n : ℕ) (hn : 0 < n)
    {j k : Fin (2 * n)} {x : ℝ} (hjk : j < k) (hx : x ∈ factorCellInterval n j) :
    x ∉ factorCellInterval n k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNat : j.val + 1 ≤ k.val := Nat.succ_le_of_lt hjk
  have hReal : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hNat
  have hDiv := div_le_div_of_nonneg_right hReal hnR.le
  intro hxk
  change -1 + (j.val : ℝ) / (n : ℝ) < x ∧
    x ≤ -1 + ((j.val : ℝ) + 1) / (n : ℝ) at hx
  change -1 + (k.val : ℝ) / (n : ℝ) < x ∧
    x ≤ -1 + ((k.val : ℝ) + 1) / (n : ℝ) at hxk
  linarith only [hx.2, hDiv, hxk.1]

private theorem factorCellInterval_unique (n : ℕ) (hn : 0 < n)
    {j k : Fin (2 * n)} {x : ℝ}
    (hj : x ∈ factorCellInterval n j) (hk : x ∈ factorCellInterval n k) :
    j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (factorCellInterval_not_mem_of_lt n hn h hj hk).elim
  · exact h
  · exact (factorCellInterval_not_mem_of_lt n hn h hk hj).elim

private theorem factorCellInterval_real_volume (n : ℕ) (hn : 0 < n) (j : Fin (2 * n)) :
    volume.real (factorCellInterval n j) = (1 : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold factorCellInterval
  rw [Real.volume_real_Ioc_of_le]
  · ring
  · linarith [div_le_div_of_nonneg_right
      (show (j.val : ℝ) ≤ (j.val : ℝ) + 1 by linarith) hnR.le]

private theorem factorCellDensity_sq (n : ℕ) (hn : 0 < n)
    (a : Fin (2 * n) → ℂ) (x : ℝ) :
    ‖factorCellDensity n a x‖ ^ 2 =
      ∑ j : Fin (2 * n), (factorCellInterval n j).indicator
        (fun _ : ℝ ↦ ‖(n : ℂ) * a j‖ ^ 2) x := by
  classical
  by_cases hx : ∃ j, x ∈ factorCellInterval n j
  · obtain ⟨j, hj⟩ := hx
    have hnone : ∀ k : Fin (2 * n), k ≠ j → x ∉ factorCellInterval n k := by
      intro k hkj hk
      exact hkj (factorCellInterval_unique n hn hk hj)
    have hfactor : factorCellDensity n a x = (n : ℂ) * a j := by
      unfold factorCellDensity
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [hj]
      · intro k _ hk
        simp [hnone k hk]
    rw [hfactor, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [hj]
    · intro k _ hk
      simp [hnone k hk]
  · have hnone (j : Fin (2 * n)) : x ∉ factorCellInterval n j :=
      fun h ↦ hx ⟨j, h⟩
    simp [factorCellDensity, hnone]

/-- Factor coefficients become an L² function with exact squared mass and closed support. -/
theorem factorCellDensity_support_memLp_sq_integral (n : ℕ) (hn : 0 < n)
    (a : Fin (2 * n) → ℂ) :
    tsupport (factorCellDensity n a) ⊆ Set.Icc (-1 : ℝ) 1 ∧
      MemLp (factorCellDensity n a) 2 volume ∧
        (∫ x : ℝ, ‖factorCellDensity n a x‖ ^ 2) =
          (n : ℝ) * ∑ j : Fin (2 * n), ‖a j‖ ^ 2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    apply Function.support_subset_iff'.2
    intro x hx
    have hnone (j : Fin (2 * n)) : x ∉ factorCellInterval n j :=
      fun hj ↦ hx (factorCellInterval_subset n hn j hj)
    simp [factorCellDensity, hnone]
  · unfold factorCellDensity
    refine memLp_finsetSum _ fun j _ ↦ ?_
    exact memLp_indicator_const 2 (factorCellInterval_measurable n j).nullMeasurableSet _
      (Or.inr (factorCellInterval_finite n j))
  · have hint (j : Fin (2 * n)) : Integrable ((factorCellInterval n j).indicator
        (fun _ : ℝ ↦ ‖(n : ℂ) * a j‖ ^ 2)) volume := by
      rw [integrable_indicator_iff (factorCellInterval_measurable n j)]
      exact integrableOn_const (factorCellInterval_finite n j)
    simp_rw [factorCellDensity_sq n hn a]
    rw [integral_finsetSum _ (fun j _ ↦ hint j), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (factorCellInterval_measurable n j),
      factorCellInterval_real_volume n hn j, smul_eq_mul, norm_mul, Complex.norm_natCast]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp [hnR]

end TuranConvex
