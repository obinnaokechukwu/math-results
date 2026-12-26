module
public import ChallengeData.SparseBoxConsequences

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

open scoped BigOperators Pointwise

universe u v

noncomputable def minCost (P : ℕ→Prop) : ℕ := by
  classical exact if h : ∃ q,P q then Nat.find h else 0

noncomputable def boxMin {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) : ℕ :=
  minCost (fun q=>∃ B : Box (fun _ : Fin h=>G),Covers T B S ∧ unitCost B=q)

noncomputable def commonMin {h : ℕ} {G A : Type u} [DecidableEq A]
    (T : (Fin h→G)→A) (S : Finset A) : ℕ :=
  minCost (fun q=>∃ B : Finset G,Covers T (commonBox B) S ∧ B.card=q)

noncomputable def worstCosts {A : Type u} [Fintype A] (m : ℕ)
    (cost : Finset A→ℕ) : ℕ :=
  (mSubsets A m).sup cost

end SharpSparseBases

