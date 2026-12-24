module
public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace TuranConvex
private theorem polarPenaltyCoefficient_pos (d : ℕ) (hd : 0 < d) :
    0 < polarPenaltyCoefficient d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold polarPenaltyCoefficient
  positivity

private theorem polarPenaltyCost_completeSquare (d : ℕ) (hd : 0 < d) (s y : ℝ) :
    polarPenaltyCost d s y =
      polarPenaltyCoefficient d * (s + y + (d : ℝ) / (2 * polarPenaltyCoefficient d)) ^ 2
        - (d : ℝ) * s - (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d) := by
  have hC := ne_of_gt (polarPenaltyCoefficient_pos d hd)
  unfold polarPenaltyCost
  field_simp [hC]; ring

/-- The projected unconstrained minimizer attains the least feasible cost. -/
theorem polarPenalty_isLeast (d : ℕ) (hd : 0 < d) (s : ℝ) :
    IsLeast (polarPenaltyCost d s '' Set.Ici 0)
      (polarPenaltyCost d s (max 0 (-s - (d : ℝ) / (2 * polarPenaltyCoefficient d)))) := by
  let q : ℝ := (d : ℝ) / (2 * polarPenaltyCoefficient d)
  have hC : 0 ≤ polarPenaltyCoefficient d := (polarPenaltyCoefficient_pos d hd).le
  change IsLeast (polarPenaltyCost d s '' Set.Ici 0) (polarPenaltyCost d s (max 0 (-s - q)))
  refine ⟨⟨max 0 (-s - q), le_max_left _ _, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change 0 ≤ y at hy
  rw [polarPenaltyCost_completeSquare d hd, polarPenaltyCost_completeSquare d hd]
  change
    polarPenaltyCoefficient d * (s + max 0 (-s - q) + q) ^ 2 - (d : ℝ) * s -
        (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d) ≤
      polarPenaltyCoefficient d * (s + y + q) ^ 2 - (d : ℝ) * s -
        (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d)
  by_cases hs : -q ≤ s
  · rw [max_eq_left (by linarith : -s - q ≤ 0), add_zero]
    have hprod : 0 ≤ y * (y + 2 * (s + q)) := mul_nonneg hy (by linarith)
    have hsq : (s + q) ^ 2 ≤ (s + y + q) ^ 2 := by nlinarith only [hprod]
    linarith [mul_le_mul_of_nonneg_left hsq hC]
  · rw [max_eq_right (by linarith [lt_of_not_ge hs] : 0 ≤ -s - q)]
    have hzero : s + (-s - q) + q = 0 := by ring
    rw [hzero]
    have hsq : (0 : ℝ) ^ 2 ≤ (s + y + q) ^ 2 := by simpa using sq_nonneg (s + y + q)
    linarith [mul_le_mul_of_nonneg_left hsq hC]

/-- The attained scalar penalty has a quadratic branch and an affine branch. -/
theorem polarPenalty_eq_piecewise (d : ℕ) (hd : 0 < d) (s : ℝ) :
    polarPenalty d s =
      if -((d : ℝ) / (2 * polarPenaltyCoefficient d)) ≤ s then
        polarPenaltyCoefficient d * s ^ 2
      else
        -(d : ℝ) * s - (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d) := by
  let q : ℝ := (d : ℝ) / (2 * polarPenaltyCoefficient d)
  unfold polarPenalty
  rw [(polarPenalty_isLeast d hd s).csInf_eq]
  change polarPenaltyCost d s (max 0 (-s - q)) =
    if -q ≤ s then polarPenaltyCoefficient d * s ^ 2
    else -(d : ℝ) * s - (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d)
  by_cases hs : -q ≤ s
  · rw [ite_eq_left hs, max_eq_left (by linarith : -s - q ≤ 0)]
    simp [polarPenaltyCost]
  · rw [ite_eq_right hs, max_eq_right (by linarith [lt_of_not_ge hs] : 0 ≤ -s - q)]
    rw [polarPenaltyCost_completeSquare d hd]
    change polarPenaltyCoefficient d * (s + (-s - q) + q) ^ 2 - (d : ℝ) * s -
        (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d) =
      -(d : ℝ) * s - (d : ℝ) ^ 2 / (4 * polarPenaltyCoefficient d)
    ring

end TuranConvex
