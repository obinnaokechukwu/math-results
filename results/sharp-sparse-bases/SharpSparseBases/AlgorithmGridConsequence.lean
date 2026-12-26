module
public import SharpSparseBases.AlgorithmSampleTrials
public import SharpSparseBases.WeightedGridCoincidences
import all SharpSparseBases.WeightedGridSelection
import all SharpSparseBases.WitnessProbability
import Mathlib.Tactic

/-! # One actual simultaneous score-good grid -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype C]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem score_grid_consequence {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (a k U : ℕ) (H : ℝ) (hH : 0<H) (hk : 0<k)
    (hsize : ∀ i,k+a*(4*axisDegree b C i)≤U+1)
    (g:GridDraw Z b) (G:RetainedGrid F g)
    (hG:totalRawSites F g≤totalRetainedSites G+totalWithinCollisions F g)
    (he:H≤gridScore F g a ((k:ℝ)^a)
      ((Fintype.card X:ℝ)*((Fintype.card C:ℝ)*Fintype.card (GridIndex b)))) :
    H≤(totalRetainedSites G:ℝ) ∧
      ∀ x x',x≠x'→∀ i,(gridBadColumns G x x' i).card≤U := by
  classical
  let R : ℝ := Fintype.card X
  let T : ℝ := (Fintype.card C:ℝ)*Fintype.card (GridIndex b)
  let B : ℝ := (k:ℝ)^a
  have hB : 0<B := by unfold B; positivity
  have hRT : 0≤R*T := by dsimp [R,T]; positivity
  let pen := ∑ x : X,∑ x' : X,∑ i : Fin d,
    if x≠x' then (crossLists F g x x' i a).card/B else 0
  have hpen : 0≤pen := by
    unfold pen
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro x' _
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  have hZcap : (totalRawSites F g:ℝ)≤R*T := by
    unfold totalRawSites
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _x : X,T := by
        apply Finset.sum_le_sum
        intro x _
        dsimp [T]
        rw [gridIndex_card]
        exact_mod_cast rawRowSites_card g hL hF x
      _ = _ := by simp [R]
  change H≤(totalRawSites F g:ℝ)-(totalWithinCollisions F g:ℝ)-R*T*pen at he
  have hpenlt : pen<1 := by
    by_contra! hh
    have hp := mul_le_mul_of_nonneg_left hh hRT
    linarith only [he,hZcap,hH,hp,(Nat.cast_nonneg (α:=ℝ) (totalWithinCollisions F g))]
  refine ⟨?_,?_⟩
  · have hcast : (totalRawSites F g:ℝ)≤(totalRetainedSites G:ℝ)+(totalWithinCollisions F g:ℝ) := by exact_mod_cast hG
    linarith only [he,hcast,mul_nonneg hRT hpen]
  · intro x x' hne i
    have hd : (crossLists F g x x' i a).card/B≤pen := by
      let term (w y : X) (j : Fin d) : ℝ :=
        if w≠y then (crossLists F g w y j a).card/B else 0
      have ht (w y : X) (j : Fin d) : 0≤term w y j := by
        unfold term
        split <;> positivity
      change _≤∑ w : X,∑ y : X,∑ j : Fin d,term w y j
      calc
        _ = term x x' i := by simp [term,hne]
        _ ≤ ∑ j : Fin d,term x x' j :=
          Finset.single_le_sum (f:=term x x') (fun j _=>ht x x' j) (Finset.mem_univ i)
        _ ≤ ∑ y : X,∑ j : Fin d,term x y j :=
          Finset.single_le_sum (f:=fun y=>∑ j : Fin d,term x y j)
            (fun y _=>Finset.sum_nonneg (fun j _=>ht x y j)) (Finset.mem_univ x')
        _ ≤ _ := Finset.single_le_sum (f:=fun w=>∑ y : X,∑ j : Fin d,term w y j)
          (fun w _=>Finset.sum_nonneg (fun y _=>Finset.sum_nonneg (fun j _=>ht w y j)))
          (Finset.mem_univ x)
    have hlt := (div_lt_iff₀ hB).mp (hd.trans_lt hpenlt)
    have hd' : (crossLists F g x x' i a).card<k^a := by
      rw [one_mul] at hlt
      change (↑(crossLists F g x x' i a).card:ℝ)<(k:ℝ)^a at hlt
      exact_mod_cast hlt
    exact gridBadColumns_bound hL hF G x x' i a k U (hsize i) hd'

end SharpSparseBases.Algorithm
