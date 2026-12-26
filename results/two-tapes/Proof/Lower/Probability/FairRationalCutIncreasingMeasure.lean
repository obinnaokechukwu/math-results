module

public import FairRationalCutSequentialCaratheodory

@[expose] public section

namespace FairPrefixMasks

open FairRationalCut

abbrev PredIncreasing (f : Nat → CutStream → Prop) :=
  ∀ i j, i ≤ j → ∀ x, f i x → f j x

/-- Count the first appearance, not every horizon at which it persists. -/
def freshIncreasingPart (f : Nat → CutStream → Prop) : Nat → CutStream → Prop
  | 0 => f 0
  | i+1 => fun x => f (i+1) x ∧ ¬ f i x

private theorem freshPart_in (f : Nat → CutStream → Prop) (i : Nat) (x : CutStream) :
    freshIncreasingPart f i x → f i x := by
  cases i with
  | zero => exact fun h => h
  | succ i => exact And.left

theorem freshIncreasingPart_disjoint (f : Nat → CutStream → Prop) (mono : PredIncreasing f) :
    PairwiseDisjointPred (freshIncreasingPart f) := by
  have separate : ∀ i j, i < j → ∀ x,
      freshIncreasingPart f i x → freshIncreasingPart f j x → False := by
    intro i j hij x hi hj
    cases j with
    | zero => exact Nat.not_lt_zero i hij
    | succ j =>
      exact hj.2 (mono i j (Nat.le_of_lt_succ hij) x (freshPart_in f i x hi))
  intro i j h x hi hj
  by_cases hij : i < j
  · exact separate i j hij x hi hj
  · have hji : j < i := by omega
    exact separate j i hji x hj hi

theorem freshIncreasingPart_measurable (f : Nat → CutStream → Prop)
    (hf : ∀ i, PurePrefixMeasurable (f i)) (i : Nat) :
    PurePrefixMeasurable (freshIncreasingPart f i) := by
  cases i with
  | zero => exact hf 0
  | succ i =>
    classical
    have e : freshIncreasingPart f (i+1) = (fun x => ¬ (¬ f (i+1) x ∨ f i x)) := by
      funext x
      apply propext
      change (f (i+1) x ∧ ¬ f i x) ↔ ¬ (¬ f (i+1) x ∨ f i x)
      by_cases a : f (i+1) x <;> by_cases b : f i x <;> simp [a,b]
    rw [e]
    let family : Nat → CutStream → Prop := fun k =>
      match k with
      | 0 => fun x => ¬ f (i+1) x
      | 1 => f i
      | _+2 => fun _ => False
    have parts : ∀ k, PurePrefixMeasurable (family k) := by
      intro k
      cases k with
      | zero => exact PurePrefixMeasurable.compl (hf (i+1))
      | succ k =>
        cases k with
        | zero => exact hf i
        | succ k => exact PurePrefixMeasurable.empty
    have same : (fun x => ¬ f (i+1) x ∨ f i x) = (fun x => ∃ k, family k x) := by
      funext x
      apply propext
      constructor
      · intro h
        cases h with
        | inl a => exact ⟨0,a⟩
        | inr b => exact ⟨1,b⟩
      · rintro ⟨k,h⟩
        cases k with
        | zero => exact Or.inl h
        | succ k =>
          cases k with
          | zero => exact Or.inr h
          | succ k => exact False.elim h
    have e' : (fun x => ¬ (¬ f (i+1) x ∨ f i x)) = (fun x => ¬ ∃ k, family k x) :=
      congrArg (fun P : CutStream → Prop => fun x => ¬ P x) same
    rw [e']
    exact PurePrefixMeasurable.compl (PurePrefixMeasurable.countableUnion family parts)

theorem freshIncreasingPart_finiteUnion (f : Nat → CutStream → Prop)
    (mono : PredIncreasing f) (i : Nat) :
    finitePredUnion (freshIncreasingPart f) (i+1) = f i := by
  induction i with
  | zero =>
    funext x
    apply propext
    constructor
    · rintro ⟨j,hj,h⟩
      have e : j = 0 := by omega
      subst j
      exact h
    · intro h
      exact ⟨0, Nat.zero_lt_succ 0, h⟩
  | succ i ih =>
    funext x
    apply propext
    rw [finitePredUnion_succ, ih]
    change (f i x ∨ (f (i+1) x ∧ ¬ f i x)) ↔ f (i+1) x
    constructor
    · intro h
      exact h.elim (mono i (i+1) (Nat.le_succ i) x) And.left
    · intro h
      by_cases p : f i x
      · exact Or.inl p
      · exact Or.inr ⟨h,p⟩

private theorem cutPrefixSum_congr_below (f g : Nat → Cut) (N : Nat)
    (h : ∀ j, j < N → f j = g j) : cutPrefixSum f N = cutPrefixSum g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change add (cutPrefixSum f N) (f N) = add (cutPrefixSum g N) (g N)
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h N (Nat.lt_succ_self N)]

/-- A real finite disjoint union is exactly its finite measured sum. -/
theorem purePrefixFair_finite_disjoint (f : Nat → CutStream → Prop)
    (hf : ∀ i, PurePrefixMeasurable (f i)) (disj : PairwiseDisjointPred f) (N : Nat) :
    rationalMaskOuterCost (finitePredUnion f N) =
      cutPrefixSum (fun i => rationalMaskOuterCost (f i)) N := by
  let U := finitePredUnion f N
  have eqPrefix : cutPrefixSum (fun i => rationalMaskOuterCost (fun x => U x ∧ f i x)) N =
      cutPrefixSum (fun i => rationalMaskOuterCost (f i)) N := by
    apply cutPrefixSum_congr_below
    intro i hi
    apply rationalMaskOuterCost_congr
    intro x
    exact ⟨And.right, fun hit => ⟨⟨i,hi,hit⟩,hit⟩⟩
  have empty : (fun x => U x ∧ ¬ finitePredUnion f N x) = (fun _ => False) := by
    funext x
    apply propext
    exact ⟨fun h => h.2 h.1, False.elim⟩
  have pay := rationalCaratheodory_finite_split U f
    (fun i => purePrefixMeasurable_isCaratheodory (hf i)) disj N
  rw [eqPrefix,empty,rationalMaskOuterCost_empty,add_zero_right] at pay
  exact pay

/-- Continuity from below on the constructed pure prefix law. The
argument reduces exactly to disjoint countable additivity. -/
theorem purePrefixFair_increasing_union (f : Nat → CutStream → Prop)
    (hf : ∀ i, PurePrefixMeasurable (f i)) (mono : PredIncreasing f) :
    rationalMaskOuterCost (fun x => ∃ i, f i x) =
      iSup (fun i => rationalMaskOuterCost (f i)) := by
  let fresh := freshIncreasingPart f
  have hp : ∀ i, PurePrefixMeasurable (fresh i) := freshIncreasingPart_measurable f hf
  have disj : PairwiseDisjointPred fresh := freshIncreasingPart_disjoint f mono
  have same : (fun x => ∃ i, fresh i x) = (fun x => ∃ i, f i x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨i,hit⟩
      exact ⟨i, freshPart_in f i x hit⟩
    · rintro ⟨i,hit⟩
      have here : finitePredUnion fresh (i+1) x := by
        change finitePredUnion (freshIncreasingPart f) (i+1) x
        rw [freshIncreasingPart_finiteUnion f mono i]
        exact hit
      obtain ⟨j,_,seen⟩ := here
      exact ⟨j,seen⟩
  have mean := purePrefixFair_countably_additive fresh hp disj
  rw [same] at mean
  have cap (i : Nat) :
      cutPrefixSum (fun j => rationalMaskOuterCost (fresh j)) (i+1) =
        rationalMaskOuterCost (f i) := by
    rw [← purePrefixFair_finite_disjoint fresh hp disj (i+1),
      freshIncreasingPart_finiteUnion f mono i]
  rw [mean]
  apply FairRationalCut.ext
  intro q
  have forward : cutSeries (fun j => rationalMaskOuterCost (fresh j)) ≤
      iSup (fun i => rationalMaskOuterCost (f i)) := by
    apply iSup_le
    intro N
    cases N with
    | zero => exact zero_le _
    | succ N =>
      rw [cap]
      exact le_iSup (fun i => rationalMaskOuterCost (f i)) N
  have backward : iSup (fun i => rationalMaskOuterCost (f i)) ≤
      cutSeries (fun j => rationalMaskOuterCost (fresh j)) := by
    apply iSup_le
    intro i
    rw [← cap i]
    exact le_iSup (cutPrefixSum (fun j => rationalMaskOuterCost (fresh j))) (i+1)
  exact ⟨forward q,backward q⟩

end FairPrefixMasks
