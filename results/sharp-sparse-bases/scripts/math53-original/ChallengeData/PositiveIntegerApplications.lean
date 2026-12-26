module
public import ChallengeData.IntegerApplications

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

theorem positive_integer_two_upper (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,2≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,0<(A n).card)
    (hu : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : Finset ℕ,
      (∀ b∈B,0<b) ∧ NatBasisCovers 2 (↑(A n)) (↑B) ∧
      (B.card:ℝ)≤(1+δ)*sparseScale 2 (N n) (A n).card := by
  sorry

end SharpSparseBases

