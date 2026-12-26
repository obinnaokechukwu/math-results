module
public import ChallengeData.WeightedLogScale

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace SharpSparseBases.WeightedAsymptotic

structure Parameters (d:ℕ) where
  N : ℕ→ℝ
  m : ℕ→ℝ
  r : ℕ→ℝ
  Wmax : ℕ→ℝ
  A : ℕ→ℝ
  W : Fin (d+1)→ℕ→ℝ
  v : ℕ→ℕ

namespace Parameters

variable {d:ℕ} (P:Parameters d)

noncomputable def L (n:ℕ) := Real.log (P.N n)

noncomputable def Pi (n:ℕ) := ∏ i,P.W i n

noncomputable def J (n:ℕ) := lowerJ (d+2) (P.N n) (P.m n) (P.Pi n)

end Parameters

end SharpSparseBases.WeightedAsymptotic

