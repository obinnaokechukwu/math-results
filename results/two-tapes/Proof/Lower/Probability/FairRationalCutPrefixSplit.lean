module

public import FairRationalCutMaskCoverExact
public import FairRationalCutAdditiveLimits

@[expose] public section

namespace FairPrefixMasks

open FairRationalCut

private theorem ratSum_append (a b : List Rat) : (a ++ b).sum = a.sum+b.sum := by
  induction a with
  | nil => exact (Rat.zero_add _).symm
  | cons x xs ih =>
    rw [List.cons_append, List.sum_cons, List.sum_cons, ih, Rat.add_assoc]

theorem ratPrefixCost_succ (f : Nat → Rat) (N : Nat) :
    ratPrefixCost f (N+1) = ratPrefixCost f N + f N := by
  unfold ratPrefixCost
  rw [List.ofFn_succ_last, ratSum_append]
  change (List.ofFn (fun i : Fin N => f i.val)).sum + (f N + 0) =
    (List.ofFn (fun i : Fin N => f i.val)).sum + f N
  rw [Rat.add_zero]

theorem ratPrefixCost_add (f g : Nat → Rat) (N : Nat) :
    ratPrefixCost (fun i => f i + g i) N = ratPrefixCost f N + ratPrefixCost g N := by
  induction N with
  | zero =>
    change (0 : Rat) = 0 + 0
    exact (Rat.zero_add 0).symm
  | succ N ih =>
    rw [ratPrefixCost_succ, ih, ratPrefixCost_succ f, ratPrefixCost_succ g]
    simp only [Rat.add_comm, Rat.add_left_comm]

theorem ratPrefixCost_mono (f : Nat → Rat) (hf : ∀ i, 0 ≤ f i)
    (i j : Nat) (h : i ≤ j) : ratPrefixCost f i ≤ ratPrefixCost f j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    exact Rat.le_refl
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      exact Rat.le_refl
    · have hj : i ≤ j := by omega
      apply Rat.le_trans (ih hj)
      rw [ratPrefixCost_succ]
      simpa only [Rat.add_zero] using
        (Rat.add_le_add_left (c := ratPrefixCost f j)).mpr (hf j)

def ratPrefixSeriesCut (f : Nat → Rat) (hf : ∀ i, 0 ≤ f i) : Cut :=
  iSup (fun N => ofRat (ratPrefixCost f N) (ratPrefixCost_nonnegative f hf N))

private theorem ofRat_congr {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = b) :
    ofRat a ha = ofRat b hb := by
  cases h
  rfl

private theorem ratPrefixSeriesCut_congr {f g : Nat → Rat}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (h : f = g) :
    ratPrefixSeriesCut f hf = ratPrefixSeriesCut g hg := by
  cases h
  rfl

theorem ratPrefixSeriesCut_add (f g : Nat → Rat) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    add (ratPrefixSeriesCut f hf) (ratPrefixSeriesCut g hg) =
      ratPrefixSeriesCut (fun i => f i+g i) (fun i => Rat.add_nonneg (hf i) (hg i)) := by
  unfold ratPrefixSeriesCut
  rw [add_iSup_nat_common
    (fun N => ofRat (ratPrefixCost f N) (ratPrefixCost_nonnegative f hf N))
    (fun N => ofRat (ratPrefixCost g N) (ratPrefixCost_nonnegative g hg N))
    (fun i j hij => (ofRat_le_iff _ _).2 (ratPrefixCost_mono f hf i j hij))
    (fun i j hij => (ofRat_le_iff _ _).2 (ratPrefixCost_mono g hg i j hij))]
  apply congrArg iSup
  funext N
  exact (add_ofRat _ _).trans (ofRat_congr _ _ (ratPrefixCost_add f g N).symm)

/-- Split each actual mask at the literal prefix, after lifting both
to the same physical finite-depth representation. -/
def splitMaskAtPrefix (s : CutStream) (d : Nat) (m : TypedCoverMask) :
    TypedCoverMask × TypedCoverMask :=
  let a := liftTo (Nat.le_max_left m.1 d) m.2
  let p := liftTo (Nat.le_max_right m.1 d) (prefixMask s d 0)
  (⟨max m.1 d, agree a p⟩, ⟨max m.1 d, remove a p⟩)

theorem splitMaskAtPrefix_in (s : CutStream) (d : Nat) (m : TypedCoverMask) (x : CutStream) :
    maskEventPred (splitMaskAtPrefix s d m).1.2 x ↔
      maskEventPred m.2 x ∧ maskEventPred (prefixMask s d 0) x := by
  simp only [splitMaskAtPrefix, maskEventPred, eval_agree, eval_liftTo, Bool.and_eq_true_iff]

theorem splitMaskAtPrefix_out (s : CutStream) (d : Nat) (m : TypedCoverMask) (x : CutStream) :
    maskEventPred (splitMaskAtPrefix s d m).2.2 x ↔
      maskEventPred m.2 x ∧ ¬ maskEventPred (prefixMask s d 0) x := by
  simp only [splitMaskAtPrefix, maskEventPred, eval_remove, eval_liftTo]
  cases hM : eval m.2 x 0 <;> cases hP : eval (prefixMask s d 0) x 0 <;> decide

theorem splitMaskAtPrefix_price (s : CutStream) (d : Nat) (m : TypedCoverMask) :
    ratWeight (splitMaskAtPrefix s d m).1.2 + ratWeight (splitMaskAtPrefix s d m).2.2 =
      ratWeight m.2 :=
  (ratWeight_cut _ _).trans (ratWeight_lift (Nat.le_max_left m.1 d) m.2)

def insideRationalMaskCover {S : CutStream → Prop} (s : CutStream) (d : Nat)
    (c : RationalMaskCover S) :
    RationalMaskCover (fun x => S x ∧ maskEventPred (prefixMask s d 0) x) :=
  { masks := fun i => (splitMaskAtPrefix s d (c.masks i)).1
    covers := fun x hx => by
      obtain ⟨i, hit⟩ := c.covers x hx.1
      exact ⟨i, (splitMaskAtPrefix_in s d (c.masks i) x).mpr ⟨hit, hx.2⟩⟩ }

def outsideRationalMaskCover {S : CutStream → Prop} (s : CutStream) (d : Nat)
    (c : RationalMaskCover S) :
    RationalMaskCover (fun x => S x ∧ ¬ maskEventPred (prefixMask s d 0) x) :=
  { masks := fun i => (splitMaskAtPrefix s d (c.masks i)).2
    covers := fun x hx => by
      obtain ⟨i, hit⟩ := c.covers x hx.1
      exact ⟨i, (splitMaskAtPrefix_out s d (c.masks i) x).mpr ⟨hit, hx.2⟩⟩ }

theorem rationalMaskCoverCost_prefix_split {S : CutStream → Prop} (s : CutStream) (d : Nat)
    (c : RationalMaskCover S) :
    add (rationalMaskCoverCost (insideRationalMaskCover s d c))
      (rationalMaskCoverCost (outsideRationalMaskCover s d c)) = rationalMaskCoverCost c := by
  let f := fun i : Nat => ratWeight ((insideRationalMaskCover s d c).masks i).2
  let g := fun i : Nat => ratWeight ((outsideRationalMaskCover s d c).masks i).2
  let h := fun i : Nat => ratWeight (c.masks i).2
  let hf := fun i => ratWeight_nonnegative ((insideRationalMaskCover s d c).masks i).2
  let hg := fun i => ratWeight_nonnegative ((outsideRationalMaskCover s d c).masks i).2
  let hh := fun i => ratWeight_nonnegative (c.masks i).2
  change add (ratPrefixSeriesCut f hf) (ratPrefixSeriesCut g hg) = ratPrefixSeriesCut h hh
  have hs : (fun i => f i + g i) = h := funext (fun i => splitMaskAtPrefix_price s d (c.masks i))
  rw [ratPrefixSeriesCut_add]
  exact ratPrefixSeriesCut_congr _ _ hs

/-- Literal Carathéodory inequality in the hard direction on a prefix.
No outer subadditivity, countable additivity or fair law is yet claimed. -/
theorem rationalMaskOuterCost_prefix_split_le (S : CutStream → Prop) (s : CutStream) (d : Nat) :
    add (rationalMaskOuterCost (fun x => S x ∧ maskEventPred (prefixMask s d 0) x))
      (rationalMaskOuterCost (fun x => S x ∧ ¬ maskEventPred (prefixMask s d 0) x)) ≤
      rationalMaskOuterCost S := by
  apply le_iInf
  intro c
  rw [← rationalMaskCoverCost_prefix_split s d c]
  exact add_mono (iInf_le _ (insideRationalMaskCover s d c))
    (iInf_le _ (outsideRationalMaskCover s d c))

end FairPrefixMasks
