module
public import ChallengeData.PrimeParameters
public import ChallengeData.PrimeInitial

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

def SolvedBoxUpper (e : ℕ) : Prop :=
  ∀ (N : ℕ→ℕ) (X A : ℕ→Type) (Z : ℕ→Fin e→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (A n)] [∀ n i,Fintype (Z n i)],
    ∀ (T : ∀ n,SolvedTable (X n) (A n) (Z n) (Fin (N n))),
    Tendsto (fun n ↦ (N n:ℝ)) atTop atTop →
    (∀ᶠ n in atTop,Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n) →
    Tendsto (fun n ↦ log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) →
    (∀ i,Tendsto (fun n ↦ log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1)) →
    (∀ᶠ n in atTop,0<Fintype.card (A n)) →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))) atTop atTop →
    Tendsto (fun n ↦ primeSparseU (e+2) (N n) (Fintype.card (A n))/log (N n:ℝ)) atTop (𝓝 0) →
    ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∃ (R : Finset (X n)) (B : Box (Z n)) (Y : Finset (Fin (N n))),
      (∀ a : A n,∃ x∈R,∃ z : Tuple (Z n), (∀ i,z i∈B i) ∧
        (T n).F x a z∈Y) ∧
      ((R.card:ℝ)+(∑ i,((B i).card:ℝ))+Y.card)≤(1+δ)*sparseScale (e+2) (N n) (Fintype.card (A n)) ∧
      ((∑ i,((B i).card:ℝ))+Y.card)≤δ*sparseScale (e+2) (N n) (Fintype.card (A n))

end SharpSparseBases

