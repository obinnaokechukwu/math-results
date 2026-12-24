module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Order.Field

open Filter
open scoped Topology BigOperators

namespace TuranLiteralPoisson

@[expose] public noncomputable def weight {d : ℕ} (a : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, Real.exp (-a * |ξ i|)

@[expose] public noncomputable def poissonScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

public theorem poissonScale_pos_tendsto :
    (∀ n, 0 < poissonScale n) ∧ Tendsto poissonScale atTop (𝓝 0) := by
  have hp (n : ℕ) : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  refine ⟨fun n => inv_pos.mpr (hp n), ?_⟩
  exact (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

public theorem weight_pos_mono_tendsto {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    (∀ a, 0 ≤ weight a ξ) ∧
      Monotone (fun n => weight (poissonScale n) ξ) ∧
      Tendsto (fun n => weight (poissonScale n) ξ) atTop (𝓝 1) := by
  have ha : Antitone poissonScale := by
    intro n m hnm
    have h : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := add_le_add (Nat.cast_le.mpr hnm) le_rfl
    have hpos : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    exact inv_anti₀ hpos h
  refine ⟨fun a => Finset.prod_nonneg fun i _ => (Real.exp_pos (-a * |ξ i|)).le, ?_, ?_⟩
  · intro n m hnm
    unfold weight
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (ha hnm)) (abs_nonneg _))
  · have hca : Continuous (fun a : ℝ => weight a ξ) := by
      unfold weight
      exact continuous_finsetProd _ fun i _ =>
        Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    have h0 : weight 0 ξ = 1 := by simp [weight]
    have heq : ((fun a : ℝ => weight a ξ) ∘ poissonScale) =
        (fun n : ℕ => weight (poissonScale n) ξ) := by
      funext n
      rfl
    rw [← h0, ← heq]
    exact (hca.tendsto (0 : ℝ)).comp poissonScale_pos_tendsto.2
end TuranLiteralPoisson
