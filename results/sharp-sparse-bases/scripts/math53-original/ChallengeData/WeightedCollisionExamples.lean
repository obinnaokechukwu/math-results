module
public import ChallengeData.SolvedGridBridge

@[expose] public section

open Filter Topology Real

open scoped BigOperators

namespace SharpSparseBases

universe u

variable {h : ℕ} {T : Type u} [DecidableEq T] {P : Fin h→Type u}
   [∀ i,DecidableEq (P i)]

end SharpSparseBases

