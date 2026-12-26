module
public import ChallengeData.WeightedMatchNormalize

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases.WeightedMarked

def isMatching {U V : Type*} (E : Finset (U×V)) : Prop :=
  (∀ p∈E,∀ q∈E,p.1=q.1 → p=q) ∧
  (∀ p∈E,∀ q∈E,p.2=q.2 → p=q)

end SharpSparseBases.WeightedMarked

