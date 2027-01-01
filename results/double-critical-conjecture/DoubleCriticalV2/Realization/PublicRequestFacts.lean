module

public import DoubleCritical.Lemma52
import Lean.Elab.Tactic.Omega

/-! Public phase facts for revised Lemma 4.2. No probabilistic,
recognition, coverage, missing-name or witness certificate is assumed.
The followed-phase assertion is exactly part 3 of Lemma 4.1:
distinct named bin colors with their whole class in their bin,
and a special representative for every remaining color. -/

@[expose] public section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K)

structure PublicFollow (β : K→Bool) (q : ℕ) {k : ℕ}
    (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))
    (π : P) (f : B ↪ Fin k) : Prop where
  binSubset : ∀ b, D.classVertices C (f b) ⊆ D.bin π b
  binSize : ∀ b, q≤(D.classVertices C (f b)).card
  binRootType : ∀ b, ∃ v∈D.classVertices C (f b),β (D.block v)=β (D.root π)
  specialRepresentative : ∀ c, c∉Set.range f →
    ∃ x∈D.special π,x∈D.classVertices C c

/-- Combining only the preceding special-set facts and the exact
conclusions of the public partition lemma. All graph definition and
partition conditions already reside in PhaseData. -/
structure PublicRequestFacts (β : K→Bool) (p s q h : ℕ) : Prop where
  markedCard : D.marks.card≤h
  specialCard : ∀ π,(D.special π).card=p
  binCount : Fintype.card B=s
  specialTwice : ∀ v : V,∃ π θ,π≠θ ∧ v∈D.special π ∧ v∈D.special θ
  separateTwice : ∀ v w : V,v≠w → ∃ π θ,π≠θ ∧
    v∈D.special π ∧ w∉D.special π ∧ v∈D.special θ ∧ w∉D.special θ
  overlap : ∀ π θ,π≠θ → ((D.special π)∩(D.special θ)).card<p-h
  binLower : ∀ π b,q≤(D.bin π b).card
  crossBinIntersection : ∀ π θ b c,π≠θ → ((D.bin π b)∩(D.bin θ c)).card≤32
  chiExact : chi D.graph=p+s
  lossExact : ∀ X : Finset V,X.card≤h → loss D.graph (X : Set V)=D.recognitionCount X
  followed : ∀ C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin (chi D.graph)),
    ∃ π : P,∃ f : B ↪ Fin (chi D.graph),D.PublicFollow β q C π f
  typePopulation : ∀ i : Bool,2*s≤((Finset.univ : Finset V).filter
    (fun v=>β (D.block v)=i)).card

end DoubleCritical.PhaseData
