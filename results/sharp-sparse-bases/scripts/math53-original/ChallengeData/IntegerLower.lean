module
public import ChallengeData.PrimeBases
public import ChallengeData.CountingAsymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators

open Filter Topology

namespace SharpSparseBases

def windowIntegers (base w : ℕ) (S : Finset (Fin w)) : Finset ℤ :=
  S.image (fun i ↦ (base:ℤ)+i.val)

end SharpSparseBases

