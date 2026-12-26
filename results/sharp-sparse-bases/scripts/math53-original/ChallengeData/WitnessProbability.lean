module
public import ChallengeData.WitnessGreedy
import all ChallengeData.WitnessGreedy
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

namespace SharpSparseBases

universe u v w

noncomputable def uniformProb {Ω : Type u} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  by classical exact uniformMean (fun ω => if P ω then 1 else 0)

end SharpSparseBases

