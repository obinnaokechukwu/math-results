module
public import ChallengeData.FiniteFiftyConclusions

@[expose] public section

namespace SharpSparseBases

universe u

def twoTuple {G : Type u} (x y : G) : Fin 2→G := Fin.cons x (fun _=>y)

def latinEdgeColour {G A : Type u} (T : LatinTable (fun _ : Fin 2=>G) A) (p : G×G) : A :=
  T.map (twoTuple p.1 p.2)

def latinMarkedEdges {G A : Type u} [Fintype G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) : Finset (G×G) :=
  Finset.univ.filter (fun p=>latinEdgeColour T p∈S)

theorem latin_colour_perfect_matching {G A : Type u} [Nonempty G]
    (T : LatinTable (fun _ : Fin 2=>G) A) (a : A) :
    (∀ x : G,∃! y : G,latinEdgeColour T (x,y)=a) ∧
    (∀ y : G,∃! x : G,latinEdgeColour T (x,y)=a) := by
  sorry

theorem latin_rainbow_pair_iff {G A : Type u} [Fintype G] [DecidableEq G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) (R C : Finset G) :
    Covers T.map (FiniteFifty.pairBox R C) S ↔
      ∀ a∈S,∃ p∈latinMarkedEdges T S,p.1∈R ∧ p.2∈C ∧ latinEdgeColour T p=a := by
  sorry

theorem latin_exact_one_edge_per_colour {G A : Type u} [Fintype G] [DecidableEq G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) (R C : Finset G)
    (hcov : Covers T.map (FiniteFifty.pairBox R C) S) :
    ∃ E : Finset (G×G), E⊆latinMarkedEdges T S ∧
      (∀ p∈E,p.1∈R ∧ p.2∈C) ∧
      E.card=S.card ∧ (∀ a∈S,∃! p : G×G,p∈E ∧ latinEdgeColour T p=a) := by
  sorry

end SharpSparseBases

