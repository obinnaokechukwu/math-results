module

public import FairRationalCutFiniteCaratheodory

@[expose] public section

namespace FairPrefixMasks

open FairRationalCut

abbrev PairwiseDisjointPred (f : Nat → CutStream → Prop) :=
  ∀ i j, i ≠ j → ∀ x, f i x → f j x → False

def finitePredUnion (f : Nat → CutStream → Prop) (N : Nat) (x : CutStream) : Prop :=
  ∃ i < N, f i x

theorem finitePredUnion_succ (f : Nat → CutStream → Prop) (N : Nat) (x : CutStream) :
    finitePredUnion f (N+1) x ↔ finitePredUnion f N x ∨ f N x := by
  constructor
  · rintro ⟨i,hi,hit⟩
    by_cases e : i = N
    · subst i
      exact Or.inr hit
    · have before : i < N := by omega
      exact Or.inl ⟨i,before,hit⟩
  · intro hit
    cases hit with
    | inl earlier =>
      obtain ⟨i,hi,hit⟩ := earlier
      exact ⟨i, Nat.lt_succ_of_lt hi, hit⟩
    | inr now => exact ⟨N, Nat.lt_succ_self N, now⟩

/-- Exact finite paid decomposition with the same disjoint predicates
and the exact residual at the current finite cut. -/
theorem rationalCaratheodory_finite_split (S : CutStream → Prop)
    (f : Nat → CutStream → Prop) (hf : ∀ i, IsRationalCaratheodory (f i))
    (disj : PairwiseDisjointPred f) (N : Nat) :
    rationalMaskOuterCost S =
      add (cutPrefixSum (fun i => rationalMaskOuterCost (fun x => S x ∧ f i x)) N)
        (rationalMaskOuterCost (fun x => S x ∧ ¬ finitePredUnion f N x)) := by
  induction N with
  | zero =>
    have left : (fun x => S x ∧ ¬ finitePredUnion f 0 x) = S := by
      funext x
      apply propext
      constructor
      · exact And.left
      · intro hS
        exact ⟨hS, fun ⟨i,hi,_⟩ => Nat.not_lt_zero i hi⟩
    rw [left]
    exact (add_zero_left _).symm
  | succ N ih =>
    let rest := fun x => S x ∧ ¬ finitePredUnion f N x
    have paid : (fun x => rest x ∧ f N x) = (fun x => S x ∧ f N x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨hs,_⟩,hi⟩
        exact ⟨hs,hi⟩
      · rintro ⟨hs,hi⟩
        refine ⟨⟨hs,?_⟩,hi⟩
        rintro ⟨j,hj,other⟩
        exact disj j N (Nat.ne_of_lt hj) x other hi
    have remaining : (fun x => rest x ∧ ¬ f N x) =
        (fun x => S x ∧ ¬ finitePredUnion f (N+1) x) := by
      funext x
      apply propext
      rw [finitePredUnion_succ]
      constructor
      · rintro ⟨⟨hs,hn⟩,hi⟩
        exact ⟨hs,fun hit => hit.elim hn hi⟩
      · rintro ⟨hs,hn⟩
        exact ⟨⟨hs,fun hit => hn (Or.inl hit)⟩,fun hit => hn (Or.inr hit)⟩
    have split := hf N rest
    rw [paid,remaining] at split
    let acc := cutPrefixSum (fun i => rationalMaskOuterCost (fun x => S x ∧ f i x)) N
    let next := rationalMaskOuterCost (fun x => S x ∧ f N x)
    let tail := rationalMaskOuterCost (fun x => S x ∧ ¬ finitePredUnion f (N+1) x)
    calc
      _ = add acc (rationalMaskOuterCost rest) := ih
      _ = add acc (add next tail) := congrArg (add acc) split
      _ = add (add acc next) tail := (add_assoc acc next tail).symm

theorem rationalCaratheodory_disjoint_union (f : Nat → CutStream → Prop)
    (hf : ∀ i, IsRationalCaratheodory (f i)) (disj : PairwiseDisjointPred f) :
    IsRationalCaratheodory (fun x => ∃ i, f i x) := by
  apply isRationalCaratheodory_of_hard_split
  intro S
  let inside : Nat → Cut := fun i => rationalMaskOuterCost (fun x => S x ∧ f i x)
  let outside := rationalMaskOuterCost (fun x => S x ∧ ¬ (∃ i, f i x))
  have inside_le : rationalMaskOuterCost (fun x => S x ∧ ∃ i, f i x) ≤ cutSeries inside := by
    have e : (fun x => S x ∧ ∃ i, f i x) = (fun x => ∃ i, S x ∧ f i x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨hs,i,hi⟩
        exact ⟨i,hs,hi⟩
      · rintro ⟨i,hs,hi⟩
        exact ⟨hs,i,hi⟩
    rw [e]
    exact rationalMaskOuterCost_iUnion_le (fun i x => S x ∧ f i x)
  have partial_le : add (cutSeries inside) outside ≤ rationalMaskOuterCost S := by
    unfold cutSeries
    rw [add_iSup_left (0 : Nat)]
    apply iSup_le
    intro N
    have mono : outside ≤ rationalMaskOuterCost (fun x => S x ∧ ¬ finitePredUnion f N x) :=
      rationalMaskOuterCost_mono (fun x hx =>
        ⟨hx.1, fun ⟨i,_,hi⟩ => hx.2 ⟨i,hi⟩⟩)
    intro q hq
    rw [rationalCaratheodory_finite_split S f hf disj N]
    exact add_mono (fun _ p => p) mono q hq
  intro q hq
  exact partial_le q (add_mono inside_le (fun _ p => p) q hq)

theorem rationalCaratheodory_disjoint_additive (f : Nat → CutStream → Prop)
    (hf : ∀ i, IsRationalCaratheodory (f i)) (disj : PairwiseDisjointPred f) :
    rationalMaskOuterCost (fun x => ∃ i, f i x) =
      cutSeries (fun i => rationalMaskOuterCost (f i)) := by
  apply FairRationalCut.ext
  intro q
  constructor
  · exact rationalMaskOuterCost_iUnion_le f q
  · apply iSup_le _ _ ?_ q
    intro N
    let U := fun x => ∃ i, f i x
    have capEq : cutPrefixSum (fun i => rationalMaskOuterCost (fun x => U x ∧ f i x)) N =
        cutPrefixSum (fun i => rationalMaskOuterCost (f i)) N := by
      apply congrArg (fun g : Nat → Cut => cutPrefixSum g N)
      funext i
      exact rationalMaskOuterCost_congr
        (fun x => ⟨And.right, fun hit => ⟨⟨i,hit⟩,hit⟩⟩)
    have paid := rationalCaratheodory_finite_split U f hf disj N
    rw [capEq] at paid
    intro y hy
    change (rationalMaskOuterCost U).lower y
    rw [paid]
    have addZero := add_mono
      (fun _ h => h : cutPrefixSum (fun i => rationalMaskOuterCost (f i)) N ≤
        cutPrefixSum (fun i => rationalMaskOuterCost (f i)) N)
      (zero_le (rationalMaskOuterCost (fun x => U x ∧ ¬ finitePredUnion f N x)))
    rw [add_zero_right] at addZero
    exact addZero y hy

theorem rationalCaratheodory_union {A B : CutStream → Prop}
    (ha : IsRationalCaratheodory A) (hb : IsRationalCaratheodory B) :
    IsRationalCaratheodory (fun x => A x ∨ B x) := by
  classical
  have e : (fun x => A x ∨ B x) = (fun x => ¬ (¬ A x ∧ ¬ B x)) := by
    funext x
    apply propext
    by_cases a : A x <;> by_cases b : B x <;> simp [a,b]
  rw [e]
  exact rationalCaratheodory_compl
    (rationalCaratheodory_inter (rationalCaratheodory_compl ha) (rationalCaratheodory_compl hb))

theorem rationalCaratheodory_finiteUnion (f : Nat → CutStream → Prop)
    (hf : ∀ i, IsRationalCaratheodory (f i)) (N : Nat) :
    IsRationalCaratheodory (finitePredUnion f N) := by
  induction N with
  | zero =>
    have e : finitePredUnion f 0 = (fun _ => False) := by
      funext x
      exact propext ⟨fun ⟨i,hi,_⟩ => Nat.not_lt_zero i hi, False.elim⟩
    rw [e]
    exact rationalCaratheodory_empty
  | succ N ih =>
    have e : finitePredUnion f (N+1) = (fun x => finitePredUnion f N x ∨ f N x) :=
      funext (fun x => propext (finitePredUnion_succ f N x))
    rw [e]
    exact rationalCaratheodory_union ih (hf N)

private theorem first_true_at_or_before (P : Nat → Prop) (i : Nat) (h : P i) :
    ∃ j, P j ∧ ∀ k < j, ¬ P k := by
  classical
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : ∃ k < i, P k
    · obtain ⟨k,hk,hP⟩ := early
      exact ih k hk hP
    · exact ⟨i,h,fun k hk hkP => early ⟨k,hk,hkP⟩⟩

theorem rationalCaratheodory_countableUnion (f : Nat → CutStream → Prop)
    (hf : ∀ i, IsRationalCaratheodory (f i)) :
    IsRationalCaratheodory (fun x => ∃ i, f i x) := by
  let first := fun i x => f i x ∧ ¬ finitePredUnion f i x
  have each : ∀ i, IsRationalCaratheodory (first i) :=
    fun i => rationalCaratheodory_inter (hf i)
      (rationalCaratheodory_compl (rationalCaratheodory_finiteUnion f hf i))
  have disj : PairwiseDisjointPred first := by
    intro i j neq x hi hj
    by_cases lt : i < j
    · exact hj.2 ⟨i,lt,hi.1⟩
    · have lt' : j < i := by omega
      exact hi.2 ⟨j,lt',hj.1⟩
  have same : (fun x => ∃ i, f i x) = (fun x => ∃ i, first i x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj,early⟩ := first_true_at_or_before (fun k => f k x) i hi
      exact ⟨j,hj,fun ⟨k,hk,hit⟩ => early k hk hit⟩
    · rintro ⟨i,hi,_⟩
      exact ⟨i,hi⟩
  rw [same]
  exact rationalCaratheodory_disjoint_union first each disj

/-- The original fair-prefix generated sigma algebra, on predicates
over actual chronological streams, without a pre-existing measure. -/
inductive PurePrefixMeasurable : (CutStream → Prop) → Prop where
  | empty : PurePrefixMeasurable (fun _ => False)
  | prefix (s : CutStream) (d : Nat) : PurePrefixMeasurable (maskEventPred (prefixMask s d 0))
  | compl {P : CutStream → Prop} : PurePrefixMeasurable P →
      PurePrefixMeasurable (fun x => ¬ P x)
  | countableUnion (f : Nat → CutStream → Prop) :
      (∀ i, PurePrefixMeasurable (f i)) → PurePrefixMeasurable (fun x => ∃ i, f i x)

theorem purePrefixMeasurable_isCaratheodory {P : CutStream → Prop}
    (h : PurePrefixMeasurable P) : IsRationalCaratheodory P := by
  induction h with
  | empty => exact rationalCaratheodory_empty
  | «prefix» s d => exact rationalCaratheodory_prefix s d
  | compl h ih => exact rationalCaratheodory_compl ih
  | countableUnion f h ih => exact rationalCaratheodory_countableUnion f ih

/-- Countable additivity on the actual generated prefix sigma algebra.
This statement consumes the constructed cost and the disjointness of
the actual events, not an additivity axiom. -/
theorem purePrefixFair_countably_additive (f : Nat → CutStream → Prop)
    (hf : ∀ i, PurePrefixMeasurable (f i)) (disj : PairwiseDisjointPred f) :
    rationalMaskOuterCost (fun x => ∃ i, f i x) =
      cutSeries (fun i => rationalMaskOuterCost (f i)) :=
  rationalCaratheodory_disjoint_additive f (fun i => purePrefixMeasurable_isCaratheodory (hf i)) disj

end FairPrefixMasks
