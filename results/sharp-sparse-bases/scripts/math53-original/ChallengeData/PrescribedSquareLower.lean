module
public import ChallengeData.PrescribedSquareExample
public import ChallengeData.IntegerCritical

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

open WeightedAsymptotic

theorem prescribed_square_probability_tendsto_zero (a : ℝ) (ha : 1≤a)
    (N : ℕ→ℕ) (T : ∀ n,(Fin 2→Fin (N n))→Fin (N n))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun n=>uniformProbability (Fin (N n)) (criticalTargets 2 (N n))
      (fun S=>∃ B : Box (fun _ : Fin 2=>Fin (N n)),
        ((B 0).card:ℝ)≤(2*(1+a)-δ)*criticalIntegerScale (N n) ∧
        (B 1).card≤squareColumnCap a (N n) ∧ Covers (T n) B S)) atTop (𝓝 0) := by
  sorry

theorem prescribed_square_exists_hard (a : ℝ) (ha : 1≤a)
    (N : ℕ→ℕ) (T : ∀ n,(Fin 2→Fin (N n))→Fin (N n))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop,∃ S : Finset (Fin (N n)),S.card=criticalTargets 2 (N n) ∧
      ¬∃ B : Box (fun _ : Fin 2=>Fin (N n)),
        ((B 0).card:ℝ)≤(2*(1+a)-δ)*criticalIntegerScale (N n) ∧
        (B 1).card≤squareColumnCap a (N n) ∧ Covers (T n) B S := by
  sorry

end SharpSparseBases

