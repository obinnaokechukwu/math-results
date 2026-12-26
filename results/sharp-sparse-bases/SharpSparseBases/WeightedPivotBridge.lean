module
public import SharpSparseBases.WeightedGridCoincidences
public import SharpSparseBases.WeightedPivot
import Mathlib.Tactic

/-! # Actual exceptional-row branch returns to the full marked cells -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}

/-- Occupied last columns at a single actual full intermediate tuple. -/
def rawPivotColumns (F : Finset (GridCell X Y Z)) (x : X) (z : GridTuple Z) : Finset Y :=
  Finset.univ.filter (fun y=>(x,z,y)∈F)

theorem rawPivotColumns_card {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E) (x : X) (z : GridTuple Z) :
    (rawPivotColumns F x z).card≤Fintype.card C := by
  classical
  let P := rawPivotColumns F x z
  have hm (y : P) : ∃ c,(x,z,y.val)∈E c := by
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp (hF (Finset.mem_filter.mp y.property).2)
    exact ⟨c,hc⟩
  let f : P→C := fun y=>(hm y).choose
  have hi : Function.Injective f := by
    intro y y' he
    have h := (hm y').choose_spec
    change (hm y).choose=(hm y').choose at he
    rw [←he] at h
    exact Subtype.ext (hL.last_unique _ _ _ _ _ (hm y).choose_spec h)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at hc
  exact hc

omit [Fintype C] in
theorem gridCommonTuple_raw_subset {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (k : GridIndex b) :
    gridCommonTupleColumns G x x' k⊆rawPivotColumns F x (gridValue g k)∩rawPivotColumns F x' (gridValue g k) := by
  intro y hy
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hy).2
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (G.sub_raw x h1)).2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (G.sub_raw x' h2)).2⟩⟩

/-- Large row intersections, after the proved misalignment allowance,
give one genuine common index tuple with enough total coincidences. -/
theorem exceptional_common_tuple {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x : X) (S : Finset X) (U : ℕ) (J H : ℝ)
    (hbad : ∀ x'∈S,∀ i,(gridBadColumns G x x' i).card≤U)
    (hinter : ∀ x'∈S,J≤((GridRowColumns G x∩GridRowColumns G x').card:ℝ))
    (hsize : (Fintype.card (GridIndex b):ℝ)*((S.card:ℝ)*H) <
      (S.card:ℝ)*(J-d*U)) :
    ∃ k : GridIndex b, (S.card:ℝ)*H < ∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ) := by
  classical
  by_contra! hn
  have hsum : (S.card:ℝ)*(J-d*U)≤∑ x'∈S,∑ k : GridIndex b,((gridCommonTupleColumns G x x' k).card:ℝ) := by
    calc
      _ = ∑ _x'∈S,(J-d*U) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun x' hx'=>by
        have he : ((GridRowColumns G x∩GridRowColumns G x').card:ℝ)≤
          d*U+∑ k : GridIndex b,((gridCommonTupleColumns G x x' k).card:ℝ) := by
          exact_mod_cast grid_common_tuple_count G x x' U (hbad x' hx')
        linarith only [he,hinter x' hx'])
  rw [Finset.sum_comm] at hsum
  have hb : (∑ k : GridIndex b,∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ)) ≤
      ∑ _k : GridIndex b,(S.card:ℝ)*H := Finset.sum_le_sum (fun k _=>hn k)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  exact (not_lt_of_ge (hsum.trans hb)) hsize

/-- On the selected common tuple, the exceptional branch returns to
actual original cells (not pooled indices). A positive marked box has
the explicit manuscript cost per mark. -/
theorem exceptional_weighted_pivot {E : C→Finset (GridCell X Y Z)} (hL : PartialGridLatin E)
    {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E) {g : GridDraw Z b}
    (G : RetainedGrid F g) (x : X) (S : Finset X) (k : GridIndex b)
    (H W : ℝ) (hH : 0<H) (hW : 0≤W) (hr0 : 0<Fintype.card C) {s : ℕ} (hs : 0<s)
    (hcount : (S.card:ℝ)*H≤∑ x'∈S,((gridCommonTupleColumns G x x' k).card:ℝ))
    (hslarge : (s:ℝ)*Fintype.card C ≤ (S.card:ℝ)*H/2) :
    ∃ rows : Finset X,rows⊆S ∧ rows.card=s ∧
      ∃ cols : Finset {y // y∈rawPivotColumns F x (gridValue g k)},
        0<(weightedPivotCovered E (gridValue g k) rows (rawPivotColumns F x (gridValue g k)) cols).card ∧
        (s:ℝ)+W*(d+(cols.card:ℝ))≤
          (4/H*((s:ℝ)+W*(d+(Fintype.card C:ℝ)/s)))*
            (weightedPivotCovered E (gridValue g k) rows (rawPivotColumns F x (gridValue g k)) cols).card := by
  classical
  let z := gridValue g k
  let P := rawPivotColumns F x z
  let r : ℝ := Fintype.card C
  let J := S.filter (fun x'=>H/2≤(gridCommonTupleColumns G x x' k).card)
  have hcap (x' : X) : ((gridCommonTupleColumns G x x' k).card:ℝ)≤r := by
    have hsub := gridCommonTuple_raw_subset G x x' k
    unfold r
    exact_mod_cast (Finset.card_le_card (hsub.trans Finset.inter_subset_left)).trans
      (rawPivotColumns_card hL F hF x z)
  have hJ : (S.card:ℝ)*H/2≤(J.card:ℝ)*r := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S
      (fun x'=>H/2≤(gridCommonTupleColumns G x x' k).card)
      (fun x'=>((gridCommonTupleColumns G x x' k).card:ℝ))
    have h1 : (∑ x'∈J,((gridCommonTupleColumns G x x' k).card:ℝ))≤(J.card:ℝ)*r := by
      calc
        _ ≤ ∑ x'∈J,r := Finset.sum_le_sum (fun x' _=>hcap x')
        _ = _ := by simp
    have h2 : (∑ x'∈S.filter (fun x'=>¬H/2≤(gridCommonTupleColumns G x x' k).card),
      ((gridCommonTupleColumns G x x' k).card:ℝ))≤(S.card:ℝ)*(H/2) := by
      calc
        _ ≤ ∑ _x'∈S.filter (fun x'=>¬H/2≤(gridCommonTupleColumns G x x' k).card),H/2 :=
          Finset.sum_le_sum (fun x' hx'=>le_of_lt (not_le.mp (Finset.mem_filter.mp hx').2))
        _ = ((S.filter (fun x'=>¬H/2≤(gridCommonTupleColumns G x x' k).card)).card:ℝ)*(H/2) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    change (∑ x'∈J,_) + _ = _ at hsplit
    linarith only [h1,h2,hsplit,hcount]
  have hr : 0<r := by unfold r; exact_mod_cast hr0
  have hsj : s≤J.card := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_of_mul_le_mul_right _ hr
    exact hslarge.trans hJ
  obtain ⟨rows,hrows,hcard⟩ := Finset.exists_subset_card_eq hsj
  have hgood (x' : X) (hx' : x'∈rows) :
      H/2≤((P.filter (fun y=>(x',z,y)∈MarkedCells E)).card:ℝ) := by
    have hh := (Finset.mem_filter.mp (hrows hx')).2
    have hsub : gridCommonTupleColumns G x x' k⊆P.filter (fun y=>(x',z,y)∈MarkedCells E) := by
      intro y hy
      obtain ⟨hp,hp'⟩ := Finset.mem_inter.mp (gridCommonTuple_raw_subset G x x' k hy)
      exact Finset.mem_filter.mpr ⟨hp,hF (Finset.mem_filter.mp hp').2⟩
    exact hh.trans (by exact_mod_cast Finset.card_le_card hsub)
  obtain ⟨cols,hcov,hcost⟩ := weightedPivot_cost hL z rows P hs hcard H W r hH hW
    (by dsimp [P,r]; exact_mod_cast rawPivotColumns_card hL F hF x z) hgood
  exact ⟨rows,hrows.trans (Finset.filter_subset _ _),hcard,cols,hcov,hcost⟩

end SharpSparseBases
