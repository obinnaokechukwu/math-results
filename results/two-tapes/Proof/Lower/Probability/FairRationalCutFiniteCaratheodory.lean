module

public import FairRationalCutOuterSubadditivity

@[expose] public section

namespace FairPrefixMasks

open FairRationalCut

theorem rationalMaskOuterCost_congr {S T : CutStream → Prop} (h : ∀ x, S x ↔ T x) :
    rationalMaskOuterCost S = rationalMaskOuterCost T :=
  congrArg rationalMaskOuterCost (funext (fun x => propext (h x)))

theorem rationalMaskOuterCost_empty : rationalMaskOuterCost (fun _ => False) = zero := by
  have equal : (fun _ : CutStream => False) = maskEventPred (Mask.leaf false) := by
    funext x
    apply propext
    change False ↔ false = true
    decide
  rw [equal, rationalMaskOuterCost_mask]
  apply FairRationalCut.ext
  intro q
  change (q < ratWeight (Mask.leaf false)) ↔ q < 0
  have base : ratWeight (Mask.leaf false) = 0 := Rat.zero_mkRat 1
  rw [base]

theorem rationalMaskOuterCost_total :
    rationalMaskOuterCost (fun _ => True) = ofRat 1 (by decide) := by
  have equal : (fun _ : CutStream => True) = maskEventPred (Mask.leaf true) := by
    funext x
    apply propext
    change True ↔ true = true
    decide
  rw [equal, rationalMaskOuterCost_mask]
  apply FairRationalCut.ext
  intro q
  change (q < ratWeight (Mask.leaf true)) ↔ q < 1
  have base : ratWeight (Mask.leaf true) = 1 := Rat.mkRat_self (1 : Rat)
  rw [base]

private def twoPred (A B : CutStream → Prop) : Nat → CutStream → Prop
  | 0 => A
  | 1 => B
  | _+2 => fun _ => False

private theorem twoPred_union (A B : CutStream → Prop) :
    (fun x => ∃ i, twoPred A B i x) = (fun x => A x ∨ B x) := by
  funext x
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Or.inl hi
    | succ i =>
      cases i with
      | zero => exact Or.inr hi
      | succ i => exact False.elim hi
  · intro h
    cases h with
    | inl a => exact ⟨0,a⟩
    | inr b => exact ⟨1,b⟩

private theorem twoPred_cost_stable (A B : CutStream → Prop) (j : Nat) :
    cutPrefixSum (fun i => rationalMaskOuterCost (twoPred A B i)) (j+2) =
      add (rationalMaskOuterCost A) (rationalMaskOuterCost B) := by
  induction j with
  | zero =>
    change add (add zero (rationalMaskOuterCost A)) (rationalMaskOuterCost B) =
      add (rationalMaskOuterCost A) (rationalMaskOuterCost B)
    rw [add_zero_left]
  | succ j ih =>
    change add (cutPrefixSum (fun i => rationalMaskOuterCost (twoPred A B i)) (j+2))
      (rationalMaskOuterCost (fun _ => False)) =
      add (rationalMaskOuterCost A) (rationalMaskOuterCost B)
    rw [ih, rationalMaskOuterCost_empty, add_zero_right]

theorem rationalMaskOuterCost_union_le (A B : CutStream → Prop) :
    rationalMaskOuterCost (fun x => A x ∨ B x) ≤
      add (rationalMaskOuterCost A) (rationalMaskOuterCost B) := by
  intro q hq
  have supBound : cutSeries (fun i => rationalMaskOuterCost (twoPred A B i)) ≤
      add (rationalMaskOuterCost A) (rationalMaskOuterCost B) := by
    apply iSup_le
    intro n
    cases n with
    | zero => exact zero_le _
    | succ n =>
      cases n with
      | zero =>
        change add zero (rationalMaskOuterCost A) ≤
          add (rationalMaskOuterCost A) (rationalMaskOuterCost B)
        rw [add_zero_left]
        have g := add_mono (fun u h => h : rationalMaskOuterCost A ≤ rationalMaskOuterCost A)
          (zero_le (rationalMaskOuterCost B))
        rw [add_zero_right] at g
        exact g
      | succ n => rw [twoPred_cost_stable A B n]; exact fun _ h => h
  exact supBound q
    (rationalMaskOuterCost_iUnion_le (twoPred A B) q (by rw [twoPred_union]; exact hq))

/-- The exact cut equality for every test predicate. -/
abbrev IsRationalCaratheodory (P : CutStream → Prop) :=
  ∀ S : CutStream → Prop,
    rationalMaskOuterCost S =
      add (rationalMaskOuterCost (fun x => S x ∧ P x))
        (rationalMaskOuterCost (fun x => S x ∧ ¬ P x))

theorem split_reverse_le (S P : CutStream → Prop) :
    rationalMaskOuterCost S ≤
      add (rationalMaskOuterCost (fun x => S x ∧ P x))
        (rationalMaskOuterCost (fun x => S x ∧ ¬ P x)) := by
  classical
  have parts : S = (fun x => (S x ∧ P x) ∨ (S x ∧ ¬ P x)) := by
    funext x
    apply propext
    constructor
    · intro hx
      by_cases hxP : P x
      · exact Or.inl ⟨hx,hxP⟩
      · exact Or.inr ⟨hx,hxP⟩
    · intro h
      exact h.elim And.left And.left
  intro q hq
  apply rationalMaskOuterCost_union_le _ _ q
  rw [← parts]
  exact hq

theorem isRationalCaratheodory_of_hard_split (P : CutStream → Prop)
    (h : ∀ S, add (rationalMaskOuterCost (fun x => S x ∧ P x))
      (rationalMaskOuterCost (fun x => S x ∧ ¬ P x)) ≤ rationalMaskOuterCost S) :
    IsRationalCaratheodory P := by
  intro S
  apply FairRationalCut.ext
  intro q
  exact ⟨split_reverse_le S P q, h S q⟩

theorem rationalCaratheodory_prefix (s : CutStream) (d : Nat) :
    IsRationalCaratheodory (maskEventPred (prefixMask s d 0)) :=
  isRationalCaratheodory_of_hard_split _ (fun S => rationalMaskOuterCost_prefix_split_le S s d)

theorem rationalCaratheodory_empty : IsRationalCaratheodory (fun _ => False) := by
  intro S
  have e1 : (fun x => S x ∧ False) = (fun _ => False) :=
    funext (fun _ => propext (by simp))
  have e2 : (fun x => S x ∧ ¬ False) = S :=
    funext (fun _ => propext (by simp))
  rw [e1,e2,rationalMaskOuterCost_empty,add_zero_left]

theorem rationalCaratheodory_compl {P : CutStream → Prop} (h : IsRationalCaratheodory P) :
    IsRationalCaratheodory (fun x => ¬ P x) := by
  classical
  intro S
  have equal : (fun x => S x ∧ ¬¬ P x) = (fun x => S x ∧ P x) :=
    funext (fun _ => propext (by simp))
  rw [equal,add_comm]
  exact h S

theorem rationalCaratheodory_inter {A B : CutStream → Prop}
    (ha : IsRationalCaratheodory A) (hb : IsRationalCaratheodory B) :
    IsRationalCaratheodory (fun x => A x ∧ B x) := by
  intro S
  let keep := fun x => S x ∧ A x
  let leave := fun x => S x ∧ ¬ (A x ∧ B x)
  have inside : (fun x => leave x ∧ A x) = (fun x => keep x ∧ ¬ B x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨hs, hab⟩, a⟩
      exact ⟨⟨hs,a⟩, fun b => hab ⟨a,b⟩⟩
    · rintro ⟨⟨hs,a⟩, nb⟩
      exact ⟨⟨hs,fun p => nb p.2⟩,a⟩
  have outside : (fun x => leave x ∧ ¬ A x) = (fun x => S x ∧ ¬ A x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨hs,_⟩,na⟩
      exact ⟨hs,na⟩
    · rintro ⟨hs,na⟩
      exact ⟨⟨hs,fun ab => na ab.1⟩,na⟩
  have residual : rationalMaskOuterCost leave =
      add (rationalMaskOuterCost (fun x => keep x ∧ ¬ B x))
        (rationalMaskOuterCost (fun x => S x ∧ ¬ A x)) := by
    have h := ha leave
    rw [inside,outside] at h
    exact h
  have kept : (fun x => keep x ∧ B x) = (fun x => S x ∧ (A x ∧ B x)) :=
    funext (fun _ => propext and_assoc)
  calc
    rationalMaskOuterCost S = add (rationalMaskOuterCost keep)
        (rationalMaskOuterCost (fun x => S x ∧ ¬ A x)) := ha S
    _ = add (add (rationalMaskOuterCost (fun x => keep x ∧ B x))
          (rationalMaskOuterCost (fun x => keep x ∧ ¬ B x)))
        (rationalMaskOuterCost (fun x => S x ∧ ¬ A x)) :=
      congrArg (fun q => add q (rationalMaskOuterCost (fun x => S x ∧ ¬ A x))) (hb keep)
    _ = add (rationalMaskOuterCost (fun x => S x ∧ (A x ∧ B x)))
        (rationalMaskOuterCost leave) := by rw [add_assoc,kept,← residual]

end FairPrefixMasks
