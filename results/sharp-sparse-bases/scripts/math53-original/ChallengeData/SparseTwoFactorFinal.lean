module
public import ChallengeData.SparsePermutations
public import ChallengeData.SparseFinalCorollaries
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace SharpSparseBases

open Real Filter Topology

universe u

theorem group_two_worst_actual (G : ℕ→Type u) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    Tendsto (fun n=>(worstCostsAtMost ⌊sqrt (Fintype.card (G n):ℝ)⌋₊
      (groupBasisMin (G:=G n) 2):ℝ)/
      (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ)))
      atTop (𝓝 4) := by
  sorry

theorem group_two_typical_actual (G : ℕ→Type u) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) ⌊sqrt (Fintype.card (G n):ℝ)⌋₊
      (fun S=> (1-ε)*4≤(groupBasisMin 2 S:ℝ)/
          (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ)) ∧
        (groupBasisMin 2 S:ℝ)/
          (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ))≤(1+ε)*4)) atTop (𝓝 1) := by
  sorry

theorem permutations_hard_leading (N : ℕ→ℕ) (hNp : ∀ n,0<N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,
      ∃ perms : Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n)),
      ∀ R C : Finset (Fin (N n)), (∀ a,∃ x∈R,perms a x∈C)→
        (4-ε)*criticalScale 2 (N n)<(R.card:ℝ)+C.card := by
  sorry

end SharpSparseBases

