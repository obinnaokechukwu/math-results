module
public import ChallengeData.SparseSharpConclusions

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

open scoped Pointwise

universe u

def FullSparseUpper (h : ℕ) (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n) : Prop :=
  ∀ row : Fin h,∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→
    ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
      (unitCost B:ℝ)≤(1+ε)*sparseValue h (Fintype.card (G n)) (m n) ∧
      (otherCost row B:ℝ)≤ε*sparseValue h (Fintype.card (G n)) (m n)

noncomputable def groupBasisMin {G : Type u} [Group G] [DecidableEq G] (h : ℕ) (S : Finset G)
    : ℕ :=
  minCost (fun q=>∃ B : Finset G,S⊆B^h ∧ B.card=q)

end SharpSparseBases

