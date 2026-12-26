module
public import ChallengeData.ThinBases
public import ChallengeData.CountingAsymptotics
public import ChallengeData.PrimeCounts

@[expose] public section

open Filter Topology Real

namespace SharpSparseBases

noncomputable def primeSparseU (h N m : ℕ) : ℝ :=
  log (rootScale h N*log N/(m:ℝ))

noncomputable def sparseScale (h N m : ℕ) : ℝ :=
  ((h:ℝ)^2/(h-1:ℕ))*(m:ℝ)*primeSparseU h N m/log N

end SharpSparseBases

