module
public import ChallengeData.SparseFullActual
public import ChallengeData.WeightedRobustApplications
public import ChallengeData.FiniteFiftyConclusions

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

universe u

theorem permutations_critical_upper (N : ℕ→ℕ) (hNpos : ∀ n,0<N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (perm : ∀ n,Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n))) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∃ R C : Finset (Fin (N n)),
      (∀ a,∃ x∈R,perm n a x∈C) ∧
      ((R.card:ℝ)+C.card)≤(4+ε)*criticalScale 2 (N n) := by
  sorry

end SharpSparseBases

