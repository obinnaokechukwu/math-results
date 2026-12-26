module
public import ChallengeData.UnweightedOverlap
public import ChallengeData.WitnessRetention
import all ChallengeData.WitnessGreedy
import all ChallengeData.WitnessProbability

@[expose] public section

namespace SharpSparseBases

universe u

variable {X A Last : Type u} {d : ℕ} {Z : Fin d → Type u}

variable [Fintype A] [DecidableEq Last]

noncomputable def pivotIncidences (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (a : A) : Finset {l // l ∈ rowOutputs T x z} :=
  by classical exact Finset.univ.filter (fun l => ∃ y∈rows, T.F y a z = l.val)

noncomputable def pivotCovered (T : SolvedTable X A Z Last) (x : X) (z : Tuple Z)
    (rows : Finset X) (columns : Finset {l // l ∈ rowOutputs T x z}) : Finset A :=
  by classical exact Finset.univ.filter fun a => (pivotIncidences T x z rows a ∩ columns).Nonempty

theorem commonRow_pivot [Nonempty A] [Fintype (Tuple Z)] [Nonempty (Tuple Z)] [DecidableEq X]
    (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X)
    (H W : ℝ) (hH : 0<H) (hW : 1≤W) (hG : ∀ y∈neighbors,H<overlapTotal T x y)
    {s : ℕ} (hs : 0<s) (hs' : (s:ℝ) ≤ (neighbors.card:ℝ)*H/(2*Fintype.card A)) :
    ∃ (z : Tuple Z) (rows : Finset X) (cols : Finset {l // l∈rowOutputs T x z}),
      rows ⊆ neighbors ∧ rows.card=s ∧ 0 < (pivotCovered T x z rows cols).card ∧
      ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤
        (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) * (pivotCovered T x z rows cols).card := by
  sorry

theorem commonRow_pivot_no_intermediate [Nonempty A] [Fintype (Tuple Z)]
    [Nonempty (Tuple Z)] [Subsingleton (Tuple Z)] [DecidableEq X]
    (T : SolvedTable X A Z Last) (x : X) (neighbors : Finset X)
    (H W : ℝ) (hH : 0<H) (hW : 1≤W) (hG : ∀ y∈neighbors,H<overlapTotal T x y)
    {s : ℕ} (hs : 0<s) (hs' : s ≤ neighbors.card) :
    ∃ (z : Tuple Z) (rows : Finset X) (cols : Finset {l // l∈rowOutputs T x z}),
      rows ⊆ neighbors ∧ rows.card=s ∧ 0 < (pivotCovered T x z rows cols).card ∧
      ((s:ℝ)+W*(d+(cols.card:ℝ))) ≤
        (4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))) * (pivotCovered T x z rows cols).card := by
  sorry

end SharpSparseBases

