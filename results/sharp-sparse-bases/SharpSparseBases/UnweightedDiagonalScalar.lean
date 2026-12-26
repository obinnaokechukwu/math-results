module
public import SharpSparseBases.WeightedMarked
@[expose] public section
namespace SharpSparseBases
/-- The source's two diagonal bounds, using the same finite sum and taking the smaller. -/
theorem diagonal_sum_bound (r k : ℕ) (rho : ℝ) (hrho : 0≤rho) :
    WeightedMarked.overlapSum r k rho ≤
      min (Real.exp ((k:ℝ)*r*rho)) (Real.exp (2*Real.sqrt ((k:ℝ)*r*rho))) := by
  apply le_min _ (WeightedMarked.overlapSum_exp r k hrho)
  unfold WeightedMarked.overlapSum
  calc
    _ ≤ ∑ j∈Finset.range (k+1), ((k:ℝ)*r*rho)^j/(j.factorial:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hk : (k.choose j:ℝ)≤(k:ℝ)^j := by exact_mod_cast Nat.choose_le_pow k j
      have hr : (r.choose j:ℝ)≤(r:ℝ)^j/(j.factorial:ℝ) := Nat.choose_le_pow_div j r
      calc
        _ ≤ (k:ℝ)^j*((r:ℝ)^j/(j.factorial:ℝ))*rho^j :=
          mul_le_mul_of_nonneg_right (mul_le_mul hk hr (by positivity) (by positivity)) (pow_nonneg hrho _)
        _ = _ := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _
end SharpSparseBases
