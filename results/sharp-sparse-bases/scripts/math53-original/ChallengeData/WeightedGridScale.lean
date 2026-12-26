module
public import ChallengeData.WeightedGridCoincidences
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SharpSparseBases

section GridScale

universe u

variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

theorem grid_trimmed_from_power_envelopes {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (K Q G : ℝ) (hK : (32*(8*(d+2)):ℝ)+8≤K)
    (hRN : (Fintype.card X:ℝ)≤K^(100*(d+2))) (hR : 0<Fintype.card X)
    (hTlo : K^(100*(d+2)-101)≤(Fintype.card C:ℝ)*Fintype.card (GridIndex b))
    (hThi : (Fintype.card C:ℝ)*Fintype.card (GridIndex b)≤K^(100*(d+2)-99))
    (hQ : 0≤Q) (hQK : Q≤K) (hG : 0<G) (hGK : G≤K)
    (haxis : ∀ i,(K^99:ℝ)≤b i)
    (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤Q/K^(100*(d+2)))
    (hFsize : 8*(Fintype.card X:ℝ)*Fintype.card (GridTuple Z)*Fintype.card C/G≤F.card) :
    let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
    let T0 := ⌊T/G⌋₊
    let U := ⌊T/(⌈K^25⌉₊:ℝ)⌋₊
    ∃ g : GridDraw Z b,∃ H : RetainedGrid F g,∃ S : Finset X,
      (Fintype.card X:ℝ)/G≤(S.card:ℝ) ∧
      (∀ x∈S,(GridRowColumns H x).card=T0) ∧
      (∀ x x',x≠x'→(gridMisalignedColumns H x x').card≤d*U) ∧
      (∀ x x',x≠x'→(GridRowColumns H x∩GridRowColumns H x').card≤
        d*U+∑ k : GridIndex b,(gridCommonTupleColumns H x x' k).card) := by
  sorry

end GridScale

end SharpSparseBases

