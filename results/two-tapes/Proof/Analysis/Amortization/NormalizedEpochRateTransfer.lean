module

public import Mathlib.Basic.Real.Basic
public import BinaryLogRateEnvelope

@[expose] public section

namespace TwoTapes.Schedule

/-- Transfer a paid epoch to the final prefix rate without rounding its
real coefficient or weight. The dyadic caller takes the weight to be `2^j`. -/
theorem normalizedEpochRateTransfer
    (S j τ : ℕ) (A W : ℝ)
    (hj : j ≤ S) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hEpoch : ((Nat.log 2 j + 1 : ℕ) : ℝ) * (τ : ℝ) ≤
      A * W * (j : ℝ)) :
    (Nat.log 2 S : ℝ) * (τ : ℝ) ≤ (A * (S : ℝ)) * W := by
  let t := Nat.log 2 S
  let r := Nat.log 2 j + 1
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hCast : ((j * t : ℕ) : ℝ) ≤ ((S * r : ℕ) : ℝ) :=
    Nat.cast_le.mpr (binaryLogRateEnvelope S j hj)
  have hRate : (j : ℝ) * (t : ℝ) ≤ (S : ℝ) * (r : ℝ) := by
    simpa only [Nat.cast_mul] using hCast
  change (t : ℝ) * (τ : ℝ) ≤ _
  exact le_of_mul_le_mul_left (a := (r : ℝ)) (calc
    (r : ℝ) * ((t : ℝ) * (τ : ℝ)) = (t : ℝ) * ((r : ℝ) * (τ : ℝ)) :=
      mul_left_comm (r : ℝ) (t : ℝ) (τ : ℝ)
    _ ≤ (t : ℝ) * (A * W * (j : ℝ)) := mul_le_mul_of_nonneg_left hEpoch ht
    _ = (A * W) * ((j : ℝ) * (t : ℝ)) :=
      (mul_left_comm (t : ℝ) (A * W) (j : ℝ)).trans
        (congrArg (fun x : ℝ => (A * W) * x) (mul_comm (t : ℝ) (j : ℝ)))
    _ ≤ (A * W) * ((S : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hRate (mul_nonneg hA hW)
    _ = (A * (S : ℝ)) * (W * (r : ℝ)) :=
      mul_mul_mul_comm A W (S : ℝ) (r : ℝ)
    _ = (A * (S : ℝ)) * ((r : ℝ) * W) :=
      congrArg (fun x : ℝ => (A * (S : ℝ)) * x) (mul_comm W (r : ℝ))
    _ = (r : ℝ) * ((A * (S : ℝ)) * W) :=
      mul_left_comm (A * (S : ℝ)) (r : ℝ) W) hr

end TwoTapes.Schedule
