module

public import BalancedRateOutsideContext

@[expose] public section

/-! Exact split of the original independent labels at an actual parent node. -/

namespace TwoTapes.BalancedRateWindows

/-- A node sample consists of its actual label and one independent sample
per child; a leaf has no label. Taking Atom = Fin kappa → Fin R gives the
actual per-node vector of independent uniform coordinates. -/
def LabelTreeSample (half : Nat) (Atom : Type) : Nat → Type
  | 0 => Unit
  | d + 1 => Atom × (Fin (2 * half) → LabelTreeSample half Atom d)

inductive FixedRateLocation (half target : Nat) : Nat → Type where
  | here : FixedRateLocation half target target
  | child {d : Nat} (slot : Fin (2 * half)) (below : FixedRateLocation half target d) :
      FixedRateLocation half target (d + 1)

/-- The sample outside the hole stores the ancestor atom, the actual
siblings *excluding* the hole, and the child path context. It contains
no unused copy of the sample inside the hole. -/
def OutsideLabelSample {half target d : Nat} (Atom : Type)
    (loc : FixedRateLocation half target d) : Type :=
  match loc with
  | .here => Unit
  | @FixedRateLocation.child _ _ k slot below =>
    Atom × ((i : {i : Fin (2 * half) // i ≠ slot}) → LabelTreeSample half Atom k) ×
      OutsideLabelSample Atom below

def splitLabelSample {half target d : Nat} {Atom : Type}
    (loc : FixedRateLocation half target d) (sample : LabelTreeSample half Atom d) :
    OutsideLabelSample Atom loc × LabelTreeSample half Atom target :=
  match loc with
  | .here => ((), sample)
  | .child slot below =>
    let childSplit := splitLabelSample below (sample.2 slot)
    ((sample.1, (fun i => sample.2 i.val), childSplit.1), childSplit.2)

def joinLabelSample {half target d : Nat} {Atom : Type}
    (loc : FixedRateLocation half target d)
    (pair : OutsideLabelSample Atom loc × LabelTreeSample half Atom target) :
    LabelTreeSample half Atom d :=
  match loc with
  | .here => pair.2
  | .child slot below =>
    (pair.1.1, fun i =>
      if hi : i = slot then joinLabelSample below (pair.1.2.2, pair.2)
      else pair.1.2.1 ⟨i, hi⟩)

def labelTreeToRates (half : Nat) {Atom : Type} (project : Atom → Nat) :
    (d : Nat) → LabelTreeSample half Atom d → RateLabels half d
  | 0, _ => .leaf
  | d + 1, sample => .node (project sample.1) (fun i => labelTreeToRates half project d (sample.2 i))

def zeroRateLabels (half : Nat) : (d : Nat) → RateLabels half d
  | 0 => .leaf
  | d + 1 => .node 0 (fun _ => zeroRateLabels half d)

/-- This projection depends only on outside atoms. A fixed all-zero tree
fills the unused sibling argument at the designated slot, but the
existing fill construction never consults that argument. -/
def outsideSampleToRateContext {half target d : Nat} {Atom : Type}
    (project : Atom → Nat) (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample Atom loc) : OutsideRateContext half target d :=
  match loc with
  | .here => .hole
  | @FixedRateLocation.child _ _ k slot below =>
    .atChild (project outside.1) slot
      (fun i => if h : i = slot then zeroRateLabels half k
        else labelTreeToRates half project k (outside.2.1 ⟨i, h⟩))
      (outsideSampleToRateContext project below outside.2.2)

theorem join_split_label_sample {half target d : Nat} {Atom : Type}
    (loc : FixedRateLocation half target d) (sample : LabelTreeSample half Atom d) :
    joinLabelSample loc (splitLabelSample loc sample) = sample := by
  induction loc with
  | here => rfl
  | @child k slot below ih =>
    have hChildren : (fun i : Fin (2 * half) =>
        if i = slot then joinLabelSample below (splitLabelSample below (sample.2 slot))
        else sample.2 i) = sample.2 := by
      funext i
      by_cases h : i = slot
      · subst i
        simp [ih]
      · simp [h]
    change (sample.1, fun i => if i = slot then joinLabelSample below
      (splitLabelSample below (sample.2 slot)) else sample.2 i) = sample
    rw [hChildren] <;> rfl

theorem split_join_label_sample {half target d : Nat} {Atom : Type}
    (loc : FixedRateLocation half target d)
    (pair : OutsideLabelSample Atom loc × LabelTreeSample half Atom target) :
    splitLabelSample loc (joinLabelSample loc pair) = pair := by
  induction loc with
  | here => rcases pair with ⟨⟨⟩, inside⟩; rfl
  | @child k slot below ih =>
    let siblings := pair.1.2.1
    let inner := (pair.1.2.2, pair.2)
    let rejoined (i : Fin (2 * half)) :=
      if hi : i = slot then joinLabelSample below inner else siblings ⟨i, hi⟩
    have hSiblings : (fun i : {i : Fin (2 * half) // i ≠ slot} => rejoined i.val) = siblings := by
      funext i
      have hh := i.property
      simp only [rejoined, dite_eq_right hh]
    have hSlot : rejoined slot = joinLabelSample below inner := by
      simp [rejoined]
    change ((pair.1.1, (fun i : {i : Fin (2 * half) // i ≠ slot} => rejoined i.val),
        (splitLabelSample below (rejoined slot)).1), (splitLabelSample below (rejoined slot)).2) = pair
    rw [hSiblings, hSlot, ih inner] <;> rfl

/-- Each coordinate projection of the exact sample split materializes
the very same labelled rate tree as filling its outside-only context
with the selected inside sample. -/
theorem joined_sample_is_context_fill {half target d : Nat} {Atom : Type}
    (project : Atom → Nat) (loc : FixedRateLocation half target d)
    (pair : OutsideLabelSample Atom loc × LabelTreeSample half Atom target) :
    labelTreeToRates half project d (joinLabelSample loc pair) =
      fillRateContext (outsideSampleToRateContext project loc pair.1)
        (labelTreeToRates half project target pair.2) := by
  induction loc with
  | here => rfl
  | @child k slot below ih =>
    simp only [joinLabelSample, labelTreeToRates, outsideSampleToRateContext, fillRateContext]
    apply congrArg (RateLabels.node (project pair.1.1))
    funext i
    by_cases h : i = slot
    · subst i
      simpa using (ih (pair.1.2.2, pair.2))
    · simp [h]

end TwoTapes.BalancedRateWindows
