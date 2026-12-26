module
public import ChallengeData.WitnessPeeling

@[expose] public section

namespace SharpSparseBases

universe u v

variable {I : Type u} {T : Type v} [DecidableEq I] [DecidableEq T]

def slotEndpoints (slot : T→Finset I) (C : Finset T) (i : I) : Finset T :=
  C.filter fun t => i∈slot t

def sharedSlots [Fintype I] (slot : T→Finset I) (C : Finset T) : Finset I :=
  Finset.univ.filter fun i => 2 ≤ (slotEndpoints slot C i).card

end SharpSparseBases

