module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace TihanyPublished

universe u v

variable {V : Type u} {W : Type v}

/-- Finite natural-valued chromatic number, agreeing with Mathlib's ENat value. -/
noncomputable def chi (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

/-- Delete vertices, not merely the edges incident with them. -/
def deleteVertices (G : SimpleGraph V) (X : Set V) : SimpleGraph (Xᶜ : Set V) :=
  G.induce Xᶜ

/-- Chromatic loss on deleting a set. -/
noncomputable def loss (G : SimpleGraph V) (X : Set V) : ℕ :=
  chi G - chi (deleteVertices G X)

/-- A nonempty finite graph is vertex-critical when deleting any vertex saves one color. -/
def VertexCritical (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ x : V, chi (deleteVertices G {x}) + 1 = chi G

/-- The standard connected double-critical condition: deleting both endpoints
of every edge saves exactly two colors. Connectedness includes nonemptiness. -/
def IsDoubleCritical (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y : V, G.Adj x y →
    chi (deleteVertices G {x, y}) + 2 = chi G

/-- The exact explicit threshold from Theorem 1.1. -/
def kStar : ℕ := 10 * 2 ^ 100 * 3 ^ 95 + 1

/-- Counterexample at a prescribed chromatic number. All finite vertex sets
are represented up to relabeling by Fin n. -/
def CounterexampleAt (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = k

/-- The exact headline quantifiers, recorded as a target predicate only. -/
def MainCounterexampleClaim : Prop :=
  (∀ k : ℕ, kStar ≤ k → CounterexampleAt k) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar ∧
      ∀ x : Fin n, ¬ G.IsUniversal x) ∧
  (∃ n : ℕ, ∃ G : SimpleGraph (Fin n),
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = kStar + 1 ∧
      ∃! x : Fin n, G.IsUniversal x)

/-- Graph join: all cross edges, and exactly the old edges inside each summand. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr x, Sum.inr y => H.Adj x y
    | _, _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact H.adj_symm h
  loopless := by
    constructor
    intro x
    cases x with
    | inl a => exact G.loopless.irrefl a
    | inr b => exact H.loopless.irrefl b

def cone (G : SimpleGraph V) : SimpleGraph (V ⊕ PUnit) :=
  join G (⊥ : SimpleGraph PUnit)

/-- A three-color induced set of loss two, completely joined to a large
old-copy reservoir, in an actual double-critical graph. -/
def Split82Certificate {V : Type u} (G : SimpleGraph V) : Prop :=
  IsDoubleCritical G ∧ ∃ C B : Set V,
    chi (G.induce C)=3 ∧ loss G C=2 ∧ Disjoint C B ∧
    (∀ x∈C,∀ y∈B,G.Adj x y) ∧ chi G+1≤2*(3+chi (G.induce B))

def Split82ConeType (V : Type u) : ℕ→Type u
  | 0 => V
  | j+1 => Split82ConeType V j ⊕ PUnit.{u+1}

def split82ConeGraph {V : Type u} (G : SimpleGraph V) :
    (j : ℕ)→SimpleGraph (Split82ConeType V j)
  | 0 => G
  | j+1 => cone (split82ConeGraph G j)

noncomputable def faceLoss {L : Type u} [DecidableEq L]
    (C : Finset (Finset L)) (X : Finset L) : ℕ :=
  (C.filter (fun A => A ⊆ X)).sup Finset.card

def HasCliqueMinor {V : Type u} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ branch : Fin k → Finset V,
    (∀ i, (G.induce (branch i : Set V)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (branch i) (branch j)) ∧
    (∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y)

def MarkedProfile {L : Type u} {V : Type v} (H : SimpleGraph L) (G : SimpleGraph V)
    (e : L ↪ V) (r : Set L → ℕ) : Prop :=
  (∀ x y, H.Adj x y ↔ G.Adj (e x) (e y)) ∧
  ∀ X : Set L, loss G (e '' X) = r X

def MarkedCounterexampleAt {L : Type u} (K : SimpleGraph L) (r : Set L → ℕ) (k : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), ∃ e : L ↪ Fin n,
    IsDoubleCritical G ∧ G ≠ ⊤ ∧ chi G = k ∧
    (∀ x : Fin n, ¬ G.IsUniversal x) ∧
    (∀ x : Fin n, chi G + 1 ≤ (G.neighborSet x).ncard) ∧
    HasCliqueMinor G (chi G) ∧ MarkedProfile K G e r

end TihanyPublished

namespace TihanyPublished
universe u
theorem direct96_main_counterexample : MainCounterexampleClaim := by
  sorry

theorem direct_kStar_lt_two_pow_254 : kStar < 2 ^ 254 := by
  sorry

theorem direct96_main_and_split :
    MainCounterexampleClaim ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDoubleCritical G ∧ G≠⊤ ∧ chi G=kStar ∧
      (∀ x : V,¬G.IsUniversal x) ∧ Split82Certificate G ∧
      ∀ j a b : ℕ,2≤a→2≤b→a+b=kStar+j+1 →
        ((∃ X : Set (Split82ConeType V j),
          a≤chi ((split82ConeGraph G j).induce X) ∧
          b≤chi ((split82ConeGraph G j).induce Xᶜ)) ↔ 3≤a ∧ 3≤b) := by
  sorry

theorem direct_double_critical_universality
    {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ k₀ : ℕ,∀ k : ℕ,k₀≤k →
      MarkedCounterexampleAt G₀
        (fun X : Set α => min (faceLoss K X.toFinite.toFinset+1) (chi (G₀.induce X))) k := by
  sorry

end TihanyPublished
