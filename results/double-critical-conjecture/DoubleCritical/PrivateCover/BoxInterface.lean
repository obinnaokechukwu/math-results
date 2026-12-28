module

public import Mathlib.Data.Finset.Basic

/-!
# Exact output interface of Lemma 3.1
Every coordinate with a fixed value in a box must agree. Free coordinates
can assume either bit. Privacy is with respect to all *other* boxes of
the same ordered-pair cover, not merely a selected subfamily.
The target predicate below is a statement definition, not an assertion
that the full construction has been proved.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Box (n : ℕ) := Fin n → Option Bool

def Matches {n : ℕ} (b : Box n) (w : Word n) : Prop :=
  ∀ i a, b i=some a → w i=a

def Permits {n : ℕ} (b : Box n) (i : Fin n) (a : Bool) : Prop :=
  b i=none ∨ b i=some a

def PrivateIn {n : ℕ} (C : Finset (Box n)) (b : Box n) (w : Word n) : Prop :=
  Matches b w ∧ ∀ c∈C, c≠b → ¬ Matches c w

theorem matches_permits {n : ℕ} {b : Box n} {w : Word n}
    (h : Matches b w) (i : Fin n) : Permits b i (w i) := by
  cases he : b i with
  | none => exact Or.inl he
  | some a => exact Or.inr ((h i a he).symm ▸ he)

theorem permits_iff_matches {n : ℕ} (b : Box n) (i : Fin n) (a : Bool) :
    Permits b i a ↔ ∃ w : Word n, Matches b w ∧ w i=a := by
  constructor
  · intro h
    let w : Word n := fun k => if k=i then a else (b k).getD false
    refine ⟨w,?_,by simp [w]⟩
    intro k c hk
    by_cases hki : k=i
    · subst k
      rcases h with h | h
      · rw [h] at hk
        contradiction
      · have hc := Option.some.inj (h.symm.trans hk)
        simp [w,hc]
    · simp [w,hki,hk]
  · rintro ⟨w,hw,rfl⟩
    exact matches_permits hw i

/-- Exact quantified reporting requirements. The map ρ is chosen once;
the cover depends on the ordered distinct letters a,b. -/
def ReportingProperties {n : ℕ} {U : Type*} (ρ : Word n → U) : Prop :=
  (∀ (u : U) (i : Fin n) (a : Bool), ∃ w, ρ w=u ∧ w i=a) ∧
  (∀ a b : U, a≠b → ∃ C : Finset (Box n),
    (∀ w, ρ w≠a ↔ ∃ c∈C, Matches c w) ∧
    (∀ c∈C, ∀ i v, Permits c i v →
      ∃ w : Word n, ρ w=b ∧ w i=v ∧ PrivateIn C c w))

/-- Full intended conclusion of Lemma 3.1; positivity of n follows from
the actual construction spanning a positive-dimensional field product,
and avoids a vacuous zero-bit interpretation. -/
def Lemma31Conclusion (j : ℕ) (U : Type*) : Prop :=
  ∃ n : ℕ, 0<n ∧ n≤96*j ∧ ∃ ρ : Word n → U, ReportingProperties ρ

end DoubleCritical.PrivateCover
