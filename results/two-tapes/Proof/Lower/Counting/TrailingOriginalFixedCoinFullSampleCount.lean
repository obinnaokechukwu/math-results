module

public import ActualLabelTreeFibres

@[expose] public section

namespace TwoTapes.WindowList

open TwoTapes.BalancedRateWindows

private theorem original_actual_count_transport {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) :
    countWhere (fun a => P (e a)) = countWhere P := by
  classical
  let E : {x : A // P (e x)} ≃ {y : B // P y} :=
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun y => ⟨e.symm y.val, by simpa only [e.apply_symm_apply] using y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  rw [countWhere_eq_card _ _, countWhere_eq_card P _]
  exact Fintype.card_congr E

/-- Actual original independent node labels split into outside labels,
the genuine selected parent atom, and *every* deeper replacement.
The full data word is kept as one coordinate and is never split or
resampled conditional on cheap success. -/
def originalFullSampleInformationEquiv
    {half inner d : Nat} {Word Atom : Type}
    (loc : FixedRateLocation half (inner + 1) d) :
    (Word × LabelTreeSample half Atom d) ≃
      (((Word × OutsideLabelSample Atom loc) × Atom) ×
        (Fin (2 * half) → LabelTreeSample half Atom inner)) :=
  { toFun := fun x =>
      let parts := splitLabelSample loc x.2
      (((x.1, parts.1), parts.2.1), parts.2.2)
    invFun := fun data => (data.1.1.1, joinLabelSample loc
      (data.1.1.2, (data.1.2, data.2)))
    left_inv := by
      rintro ⟨word, labels⟩
      change (word, joinLabelSample loc (splitLabelSample loc labels)) = (word, labels)
      rw [join_split_label_sample]
    right_inv := by
      rintro ⟨⟨⟨word, outside⟩, label⟩, finer⟩
      change (((word, (splitLabelSample loc (joinLabelSample loc (outside, (label, finer)))).1),
          (splitLabelSample loc (joinLabelSample loc (outside, (label, finer)))).2.1),
          (splitLabelSample loc (joinLabelSample loc (outside, (label, finer)))).2.2) =
        (((word, outside), label), finer)
      rw [split_join_label_sample] }

/-- Average an exact label-vector count on the actual full words and
label tree at a literal fixed parent. Badness is solely a full-word
predicate for the fixed raw decoder, so all outside labels occur with
the same full factor, even for words with no successful runs. -/
theorem trailing_original_full_sample_count_from_good_labels
    {half inner d : Nat} {Word Atom : Type} [Fintype Word] [Fintype Atom]
    (loc : FixedRateLocation half (inner + 1) d) (bad : Word → Prop)
    (event : Word → LabelTreeSample half Atom d → Prop) (bound : Nat)
    (good : ∀ word outside, ¬ bad word →
      countWhere (fun label : Atom => ∃ finer : Fin (2 * half) → LabelTreeSample half Atom inner,
        event word (joinLabelSample loc (outside, (label, finer)))) ≤ bound) :
    countWhere (fun x : Word × LabelTreeSample half Atom d => event x.1 x.2) ≤
      (countWhere bad * Fintype.card Atom + Fintype.card Word * bound) *
        (Fintype.card (OutsideLabelSample Atom loc) *
          Fintype.card (Fin (2 * half) → LabelTreeSample half Atom inner)) := by
  classical
  let W := Word × OutsideLabelSample Atom loc
  let F := Fin (2 * half) → LabelTreeSample half Atom inner
  let g (outside : W) (label : Atom) (finer : F) :=
    event outside.1 (joinLabelSample loc (outside.2, (label, finer)))
  let E : (Word × LabelTreeSample half Atom d) ≃ ((W × Atom) × F) :=
    originalFullSampleInformationEquiv loc
  have reindex : countWhere (fun x : Word × LabelTreeSample half Atom d => event x.1 x.2) =
      countWhere (fun x : (W × Atom) × F => g x.1.1 x.1.2 x.2) := by
    calc
      _ = countWhere (fun x : Word × LabelTreeSample half Atom d =>
          (fun y : (W × Atom) × F => g y.1.1 y.1.2 y.2) (E x)) := by
        apply countWhere_congr
        intro x
        change event x.1 x.2 ↔ event x.1 (joinLabelSample loc (splitLabelSample loc x.2))
        rw [join_split_label_sample]
      _ = _ := original_actual_count_transport E
        (fun x : (W × Atom) × F => g x.1.1 x.1.2 x.2)
  rw [reindex]
  have hTotal := fixed_information_set_average (fun x : W => bad x.1) g bound
    (fun x h => good x.1 x.2 h)
  rw [full_projection_product_count bad] at hTotal
  change countWhere (fun x : (W × Atom) × F => g x.1.1 x.1.2 x.2) ≤
    ((countWhere bad * Fintype.card (OutsideLabelSample Atom loc)) * Fintype.card Atom +
      Fintype.card (Word × OutsideLabelSample Atom loc) * bound) * Fintype.card F at hTotal
  rw [Fintype.card_prod] at hTotal
  have regroup (badCount outsideCount atomCount wordCount deeperCount : Nat) :
      ((badCount * outsideCount) * atomCount + (wordCount * outsideCount) * bound) * deeperCount =
        (badCount * atomCount + wordCount * bound) * (outsideCount * deeperCount) := by
    simp only [Nat.add_mul]
    ac_rfl
  exact Nat.le_trans hTotal (Nat.le_of_eq (regroup (countWhere bad)
    (Fintype.card (OutsideLabelSample Atom loc)) (Fintype.card Atom)
    (Fintype.card Word) (Fintype.card F)))

/-- A literal rare-column rate once the genuine finite eta and the one
fixed outside label-capacity estimate each pay half the allowance.
The denominator is the full original word × full label-tree population,
not the retained or decoded subset. -/
theorem trailing_original_full_sample_fixed_coin_rate
    {half inner d : Nat} {Word Atom : Type} [Fintype Word] [Fintype Atom]
    (loc : FixedRateLocation half (inner + 1) d) (bad : Word → Prop)
    (event : Word → LabelTreeSample half Atom d → Prop) (rare bound : Nat)
    (etaMargin : (2 * rare) * countWhere bad ≤ Fintype.card Word)
    (insideMargin : (2 * rare) * bound ≤ Fintype.card Atom)
    (good : ∀ word outside, ¬ bad word →
      countWhere (fun label : Atom => ∃ finer : Fin (2 * half) → LabelTreeSample half Atom inner,
        event word (joinLabelSample loc (outside, (label, finer)))) ≤ bound) :
    rare * countWhere (fun x : Word × LabelTreeSample half Atom d => event x.1 x.2) ≤
      Fintype.card (Word × LabelTreeSample half Atom d) := by
  let w := Fintype.card Word
  let a := Fintype.card Atom
  let o := Fintype.card (OutsideLabelSample Atom loc)
  let f := Fintype.card (Fin (2 * half) → LabelTreeSample half Atom inner)
  let base := countWhere bad * a + w * bound
  have raw : (2 * rare) * base ≤ 2 * (w * a) := by
    calc
      _ = ((2 * rare) * countWhere bad) * a + w * ((2 * rare) * bound) := by
        unfold base
        rw [Nat.mul_add]
        ac_rfl
      _ ≤ w * a + w * a := Nat.add_le_add
        (Nat.mul_le_mul_right a etaMargin) (Nat.mul_le_mul_left w insideMargin)
      _ = _ := by omega
  rw [Nat.mul_assoc] at raw
  have basePaid : rare * base ≤ w * a :=
    Nat.le_of_mul_le_mul_left raw (by decide : 0 < 2)
  have actualCard : Fintype.card (LabelTreeSample half Atom d) = o * (a * f) := by
    calc
      _ = Fintype.card (OutsideLabelSample Atom loc ×
        (Atom × (Fin (2 * half) → LabelTreeSample half Atom inner))) :=
          Fintype.card_congr (actualLabelSampleEquiv loc)
      _ = _ := by simp only [Fintype.card_prod, o, a, f]
  calc
    _ ≤ rare * (base * (o * f)) := Nat.mul_le_mul_left _
      (trailing_original_full_sample_count_from_good_labels loc bad event bound good)
    _ = (rare * base) * (o * f) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (w * a) * (o * f) := Nat.mul_le_mul_right _ basePaid
    _ = Fintype.card (Word × LabelTreeSample half Atom d) := by
      rw [Fintype.card_prod, actualCard]
      change w * a * (o * f) = w * (o * (a * f))
      ac_rfl

end TwoTapes.WindowList
