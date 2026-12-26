module

public import FairRationalCutAdditiveLimits
public import FairRationalCutFiniteBracket
public import FairRationalCutGridBudget
public import FairRationalCutBudgetSlices

@[expose] public section

namespace FairPrefixMasks

open FairRationalCut

def cutPrefixSum (a : Nat → Cut) : Nat → Cut
  | 0 => zero
  | n+1 => add (cutPrefixSum a n) (a n)

def cutSeries (a : Nat → Cut) : Cut :=
  iSup (cutPrefixSum a)

theorem cutSeries_term_le (a : Nat → Cut) (i : Nat) : a i ≤ cutSeries a := by
  intro q hq
  have hs : a i ≤ cutPrefixSum a (i+1) := by
    change a i ≤ add (cutPrefixSum a i) (a i)
    intro u hu
    have zeroAdd : (add zero (a i)).lower u := by simpa only [add_zero_left] using hu
    exact add_mono (zero_le (cutPrefixSum a i)) (fun _ h => h) u zeroAdd
  exact le_iSup (cutPrefixSum a) (i+1) q (hs q hq)

private theorem ofRat_same {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a=b) :
    ofRat a ha = ofRat b hb := by
  cases h
  rfl

theorem rationalPrefix_le_cutPrefix (f : Nat → Rat) (hf : ∀ i, 0 ≤ f i)
    (a : Nat → Cut) (h : ∀ i, ofRat (f i) (hf i) ≤ a i) (N : Nat) :
    ofRat (ratPrefixCost f N) (ratPrefixCost_nonnegative f hf N) ≤ cutPrefixSum a N := by
  induction N with
  | zero => exact fun _ h => h
  | succ N ih =>
    have same : ofRat (ratPrefixCost f (N+1)) (ratPrefixCost_nonnegative f hf (N+1)) =
        add (ofRat (ratPrefixCost f N) (ratPrefixCost_nonnegative f hf N)) (ofRat (f N) (hf N)) :=
      (ofRat_same _ _ (ratPrefixCost_succ f N)).trans (add_ofRat _ _).symm
    rw [same]
    exact add_mono ih (h N)

theorem ratPrefixCost_le_of_pointwise (f g : Nat → Rat) (h : ∀ i, f i ≤ g i) (N : Nat) :
    ratPrefixCost f N ≤ ratPrefixCost g N := by
  induction N with
  | zero => exact Rat.le_refl
  | succ N ih =>
    rw [ratPrefixCost_succ, ratPrefixCost_succ g]
    exact Rat.le_trans ((Rat.add_le_add_right (c := f N)).mpr ih)
      ((Rat.add_le_add_left (c := ratPrefixCost g N)).mpr (h N))

private structure BudgetedRow (S : CutStream → Prop) (α : Rat) (hα : 0 ≤ α) where
  cover : RationalMaskCover S
  lo : Rat
  loNonneg : 0 ≤ lo
  loBound : ofRat lo loNonneg ≤ rationalMaskOuterCost S
  coverBound : rationalMaskCoverCost cover ≤
    ofRat (lo+(α+α)) (Rat.add_nonneg loNonneg (Rat.add_nonneg hα hα))

private theorem choose_budgeted_row (S : CutStream → Prop) (q α : Rat) (hα : 0 < α)
    (outside : ¬ (rationalMaskOuterCost S).lower q) :
    Nonempty (BudgetedRow S α (Rat.le_of_lt hα)) := by
  obtain ⟨l,u,hl,lo,hu,close⟩ := finiteCut_bracket (rationalMaskOuterCost S) q α outside hα
  have ul : u < u+α := by
    simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := u)).mpr hα
  obtain ⟨c, hc⟩ := rationalMaskOuterCost_approx S u (u+α) ul hu
  have near : u+α ≤ l+(α+α) := by
    rw [← Rat.add_assoc]
    exact (Rat.add_le_add_right (c := α)).mpr close
  refine ⟨⟨c,l,hl,lo,?_⟩⟩
  intro x hx
  exact (ofRat_le_iff _ _).mpr near x (hc x hx)

private def flatten_rational_mask_covers {S : Nat → CutStream → Prop}
    (rows : (i : Nat) → RationalMaskCover (S i)) :
    RationalMaskCover (fun x => ∃ i, S i x) :=
  { masks := fun n =>
      let ij := FairSquareIndex.decode n
      (rows ij.1).masks ij.2
    covers := fun x hx => by
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := (rows i).covers x hi
      refine ⟨FairSquareIndex.encode i j, ?_⟩
      rw [FairSquareIndex.decode_encode]
      exact hj }

private theorem bounded_row_prefix {S : CutStream → Prop} (α : Rat) (hα : 0 ≤ α)
    (row : BudgetedRow S α hα) (N : Nat) :
    ratPrefixCost (fun j => ratWeight (row.cover.masks j).2) N ≤ row.lo+(α+α) := by
  apply (ofRat_le_iff _ _).mp
  intro x hx
  exact row.coverBound x
    (le_iSup (fun K => ofRat (ratPrefixCost (fun j => ratWeight (row.cover.masks j).2) K)
      (ratPrefixCost_nonnegative _ (fun j => ratWeight_nonnegative (row.cover.masks j).2) K))
      N x hx)

/-- Countable subadditivity of the genuine raw covering cost. For a
finite outside threshold we choose actual covers with summable budget,
flatten exactly once, and refute a rounded larger membership. -/
theorem rationalMaskOuterCost_iUnion_le (S : Nat → CutStream → Prop) :
    rationalMaskOuterCost (fun x => ∃ i, S i x) ≤
      cutSeries (fun i => rationalMaskOuterCost (S i)) := by
  classical
  intro q inUnion
  by_cases qInside : (cutSeries (fun i => rationalMaskOuterCost (S i))).lower q
  · exact qInside
  · obtain ⟨q', hqq', inUnion'⟩ := (rationalMaskOuterCost (fun x => ∃ i, S i x)).rounded inUnion
    obtain ⟨mid, hmid, hmid'⟩ := between hqq'
    let ε := mid-q
    have pos : 0 < ε := (Rat.lt_iff_sub_pos q mid).mp hmid
    have epsBound : q+ε < q' := by
      rw [Rat.add_comm q ε]
      change mid-q+q < q'
      rw [Rat.sub_add_cancel]
      exact hmid'
    have qn : 0 ≤ q := nonneg_of_not_lower qInside
    let a := fun i => rationalMaskOuterCost (S i)
    have allBound : cutSeries a ≤ ofRat q qn := (lower_not_iff_le_ofRat _ _ _).mp qInside
    let α := fun i => fairBudgetSlice ε i
    let ha := fun i => Rat.le_of_lt (fairBudgetSlice_pos pos i)
    let rows : (i : Nat) → BudgetedRow (S i) (α i) (ha i) := fun i =>
      Classical.choice (choose_budgeted_row (S i) q (α i) (fairBudgetSlice_pos pos i)
        (fun bad => qInside (cutSeries_term_le a i q bad)))
    let lo := fun i => (rows i).lo
    let topRow := fun i => (rows i).lo + (α i+α i)
    let covers := fun i => (rows i).cover
    let unionCover := flatten_rational_mask_covers covers
    have lowPrefix (N : Nat) : ratPrefixCost lo N ≤ q := by
      apply (ofRat_le_iff _ qn).mp
      intro u hu
      exact allBound u (le_iSup (cutPrefixSum a) N u
        (rationalPrefix_le_cutPrefix lo (fun i => (rows i).loNonneg) a
          (fun i => (rows i).loBound) N u hu))
    have upperPrefix (N : Nat) : ratPrefixCost topRow N ≤ q+ε := by
      change ratPrefixCost (fun i => lo i + (α i+α i)) N ≤ q+ε
      rw [ratPrefixCost_add]
      exact Rat.le_trans ((Rat.add_le_add_right (c := ratPrefixCost (fun i => α i+α i) N)).mpr
        (lowPrefix N)) ((Rat.add_le_add_left (c := q)).mpr (fairBudgetSlice_prefix_le pos N))
    let w := fun ij : Nat × Nat => ratWeight (((rows ij.1).cover).masks ij.2).2
    have wnn (ij : Nat × Nat) : 0 ≤ w ij := ratWeight_nonnegative _
    have budget (N : Nat) : ratPrefixCost (fun k => ratWeight (unionCover.masks k).2) N ≤ q+ε := by
      change ratPrefixCost (fun k => w (FairSquareIndex.decode k)) N ≤ q+ε
      refine Rat.le_trans (ratPrefixCost_flatten_le_square w wnn N) ?_
      exact Rat.le_trans
        (ratPrefixCost_le_of_pointwise _ topRow (fun i => bounded_row_prefix (α i) (ha i) (rows i) N) N)
        (upperPrefix N)
    have bounded : rationalMaskCoverCost unionCover ≤ ofRat (q+ε) (Rat.add_nonneg qn (Rat.le_of_lt pos)) := by
      apply iSup_le
      intro N
      exact (ofRat_le_iff _ _).mpr (budget N)
    have bad : q' < q+ε :=
      bounded q' (iInf_le (fun c : RationalMaskCover (fun x => ∃ i, S i x) => rationalMaskCoverCost c)
        unionCover q' inUnion')
    exact False.elim ((Rat.not_le.mpr bad) (Rat.le_of_lt epsBound))

end FairPrefixMasks
