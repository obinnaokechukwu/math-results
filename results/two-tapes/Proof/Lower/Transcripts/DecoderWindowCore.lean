module

public import Init

@[expose] public section

/-! Small shared exact interface for staged physical and finite counting proofs. -/

namespace TwoTapes.DecoderWindowCore

structure Guess (l v : Nat) where
  offsets : Fin v → Fin l
  distinct : Function.Injective offsets
  proposed : Fin v → Bool

abbrev Decoder (κ : Nat) :=
  (m : Nat) → Fin κ → List Bool → List Bool → Option (Guess (m / 16) (m / 64))

def wordWindowBit (word : List Bool) (start : Nat) {l : Nat} (off : Fin l) : Bool :=
  (word[start + off.val]?).getD false

def disagreements {l v : Nat} (g : Guess l v) (word : List Bool) (start : Nat) : Nat :=
  (List.ofFn fun j => if g.proposed j = wordWindowBit word start (g.offsets j) then 0 else 1).sum

def coreMatchesWindow {κ : Nat} (decode : Decoder κ) (m : Nat) (i : Fin κ) (desc : List Bool)
    (descCap adviceCap errorCap : Nat) (word : List Bool) (start : Nat) : Prop :=
  desc.length ≤ descCap ∧ start < word.length ∧ start + m / 16 ≤ word.length ∧
    ∃ (advice : List Bool) (g : Guess (m / 16) (m / 64)),
      advice.length ≤ adviceCap ∧ decode m i desc advice = some g ∧
        disagreements g word start ≤ errorCap

def guessOfPayload {l v : Nat} (payload : Fin v → Fin l × Bool)
    (h : Function.Injective (fun j => (payload j).1)) : Guess l v :=
  ⟨fun j => (payload j).1, h, fun j => (payload j).2⟩

/-- Executable exhaustive bounded quantification without a Mathlib dependency. -/
def decideFinForall :
    (n : Nat) → (P : Fin n → Prop) → (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, inst =>
    match inst 0, decideFinForall n (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h, _ => isFalse (fun all => h (all 0))
    | _, isFalse h => isFalse (fun all => h (fun i => all i.succ))
    | isTrue h0, isTrue hs => isTrue (Fin.forall_fin_succ.mpr ⟨h0, hs⟩)

def checkPayload {l v : Nat} (payload : Fin v → Fin l × Bool) : Option (Guess l v) :=
  letI : Decidable (∀ j k : Fin v, (payload j).1 = (payload k).1 → j = k) :=
    decideFinForall v (fun j => ∀ k : Fin v, (payload j).1 = (payload k).1 → j = k)
      (fun j => decideFinForall v (fun k => (payload j).1 = (payload k).1 → j = k)
        (fun _ => inferInstance))
  if h : ∀ j k : Fin v, (payload j).1 = (payload k).1 → j = k then
    some (guessOfPayload payload (fun {_ _} he => h _ _ he))
  else none

def castGuessLength {l r v : Nat} (h : l = r) (g : Guess l v) : Guess r v := h ▸ g

theorem check_payload_honest {l v : Nat} (payload : Fin v → Fin l × Bool)
    (h : Function.Injective (fun j => (payload j).1)) :
    checkPayload payload = some (guessOfPayload payload h) := by
  have hf : ∀ j k : Fin v, (payload j).1 = (payload k).1 → j = k := fun _ _ he => h he
  rw [checkPayload, dite_eq_left hf] <;> rfl

theorem cast_guess_disagreements {l r v : Nat} (h : l = r) (g : Guess l v)
    (word : List Bool) (start : Nat) :
    disagreements (castGuessLength h g) word start = disagreements g word start := by
  cases h
  rfl

end TwoTapes.DecoderWindowCore
