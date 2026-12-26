module
public import ChallengeData.UnweightedWitness
public import ChallengeData.WitnessPeeling

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d b k : ℕ} {Z : Fin d→Type u}

abbrev DrawSlot (d b : ℕ) := (Fin d×Fin b) ⊕ Fin b

abbrev DrawAlphabet (Z : Fin d→Type u) (Last : Type u) : DrawSlot d b→Type u :=
  fun | .inl p => Z p.1 | .inr _ => Last

noncomputable instance [∀ i,Fintype (Z i)] [Fintype Last] (s : DrawSlot d b) :
    Fintype (DrawAlphabet Z Last s) := by cases s <;> simp only [DrawAlphabet] <;> infer_instance

instance [∀ i,Nonempty (Z i)] [Nonempty Last] (s : DrawSlot d b) :
    Nonempty (DrawAlphabet Z Last s) := by cases s <;> simp only [DrawAlphabet] <;> infer_instance

abbrev PairTest (w₁ w₂ : UnweightedWitness A d b k) :=
  ({a // a∈w₁.1.val}) ⊕ ({a // a∈w₂.1.val})

variable (w₁ w₂ : UnweightedWitness A d b k)

def pairTestPosition (t : PairTest w₁ w₂) (i : Fin (d+1)) : Fin b :=
  match t with
  | .inl a => w₁.2 i a
  | .inr a => w₂.2 i a

def pairTestSlot (t : PairTest w₁ w₂) (i : Fin d ⊕ Unit) : DrawSlot d b :=
  match i with
  | .inl j => .inl (j,pairTestPosition w₁ w₂ t j.castSucc)
  | .inr _ => .inr (pairTestPosition w₁ w₂ t (Fin.last d))

def pairTestSlots (t : PairTest w₁ w₂) : Finset (DrawSlot d b) :=
  Finset.univ.image (pairTestSlot w₁ w₂ t)

end SharpSparseBases

