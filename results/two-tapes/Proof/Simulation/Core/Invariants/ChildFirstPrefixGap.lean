module

public import ArrayContrastEnergy

@[expose] public section

namespace TwoTapes

/-- The finite real contrast inequality in child-first summation order. -/
theorem childFirstPrefixGap (b r k : ℕ) (m : ℝ) (d : ℕ → Fin k → ℝ)
    (i : Fin k) (hm : 0 < m) (hr : 0 < r) (hrb : r < b)
    (hGap : m < |(Finset.range r).sum (fun t => d t i) - (r : ℝ) * d 0 i|) :
    let μ (u : Fin k) : ℝ := (Finset.range b).sum (fun t => d t u) / (b : ℝ)
    (b : ℝ) ^ 2 * m < (b : ℝ) ^ 4 *
      (((Finset.range b).sum (fun t =>
        (Finset.univ : Finset (Fin k)).sum (fun u => (d t u - μ u) ^ 2))) / m) := by
  have hPred : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.succ_le_of_lt hr)
  have hInside : r - 1 + 1 < b := by
    rw [hPred]
    exact hrb
  have hCast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) :=
    (Nat.cast_add_one (r - 1)).symm.trans (congrArg (fun n : ℕ => (n : ℝ)) hPred)
  have hSquare : m ^ 2 <
      ((Finset.range r).sum (fun t => d t i) - (r : ℝ) * d 0 i) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hm]; exact hGap)
  have h := head_failure_charge b (r - 1) k m d hm hInside i (by
    rw [hPred, hCast]
    exact hSquare)
  let μ (u : Fin k) : ℝ := (Finset.range b).sum (fun t => d t u) / (b : ℝ)
  change (b : ℝ) ^ 2 * m < (b : ℝ) ^ 4 *
    (((Finset.univ : Finset (Fin k)).sum (fun u =>
      (Finset.range b).sum (fun t => (d t u - μ u) ^ 2))) / m) at h
  rw [Finset.sum_comm] at h
  exact h

end TwoTapes
