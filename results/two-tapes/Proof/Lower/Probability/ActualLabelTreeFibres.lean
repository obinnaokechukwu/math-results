module

public import BalancedLabelSampleSplit
public import FixedInformationSetCounts

@[expose] public section

/-! Finite probability counting for the actual independent node-label sample. -/

namespace TwoTapes.WindowList

open TwoTapes.BalancedRateWindows

@[instance_reducible]
noncomputable def labelTreeFintype (half d : Nat) (Atom : Type) [Fintype Atom] :
    Fintype (LabelTreeSample half Atom d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih =>
    letI : Fintype (LabelTreeSample half Atom d) := ih
    exact inferInstanceAs (Fintype (Atom × (Fin (2 * half) → LabelTreeSample half Atom d)))

noncomputable instance {half d : Nat} {Atom : Type} [Fintype Atom] :
    Fintype (LabelTreeSample half Atom d) := labelTreeFintype half d Atom

@[instance_reducible]
noncomputable def outsideLabelFintype {half target d : Nat} (Atom : Type) [Fintype Atom]
    (loc : FixedRateLocation half target d) : Fintype (OutsideLabelSample Atom loc) := by
  induction loc with
  | here => exact inferInstanceAs (Fintype Unit)
  | @child k slot below ih =>
    letI : Fintype (OutsideLabelSample Atom below) := ih
    exact inferInstanceAs (Fintype
      (Atom × ({i : Fin (2 * half) // i ≠ slot} → LabelTreeSample half Atom k) ×
        OutsideLabelSample Atom below))

noncomputable instance {half target d : Nat} {Atom : Type} [Fintype Atom]
    {loc : FixedRateLocation half target d} : Fintype (OutsideLabelSample Atom loc) :=
  outsideLabelFintype Atom loc

def actualLabelSampleEquiv {half target d : Nat} {Atom : Type} (loc : FixedRateLocation half target d) :
    LabelTreeSample half Atom d ≃ (OutsideLabelSample Atom loc × LabelTreeSample half Atom target) :=
  ⟨splitLabelSample loc, joinLabelSample loc, join_split_label_sample loc, split_join_label_sample loc⟩

private theorem count_along_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) : countWhere (fun a => P (e a)) = countWhere P := by
  classical
  let E : {x : A // P (e x)} ≃ {y : B // P y} :=
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun y => ⟨e.symm y.val, by simpa only [e.apply_symm_apply] using y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  rw [countWhere_eq_card _ _, countWhere_eq_card P _]
  exact Fintype.card_congr E

/-- The conditioned slice of the *actual full sample tree* at a designated
nonleaf parent has one exact copy of the original parent-atom × finer-label
sample, for any success predicate. No outside degrees of freedom remain. -/
theorem actual_parent_label_conditioned_fibre {half inner d : Nat} {Atom : Type} [Fintype Atom]
    (loc : FixedRateLocation half (inner + 1) d) (outside : OutsideLabelSample Atom loc)
    (event : Atom → (Fin (2 * half) → LabelTreeSample half Atom inner) → Prop) :
    countWhere (fun sample : LabelTreeSample half Atom d =>
      let pieces := splitLabelSample loc sample
      pieces.1 = outside ∧ event pieces.2.1 pieces.2.2) =
      countWhere (fun z : Atom × (Fin (2 * half) → LabelTreeSample half Atom inner) => event z.1 z.2) := by
  classical
  let e : LabelTreeSample half Atom d ≃
      (OutsideLabelSample Atom loc × (Atom × (Fin (2 * half) → LabelTreeSample half Atom inner))) :=
    actualLabelSampleEquiv loc
  calc
    _ = countWhere (fun p : OutsideLabelSample Atom loc ×
      (Atom × (Fin (2 * half) → LabelTreeSample half Atom inner)) =>
        p.1 = outside ∧ event p.2.1 p.2.2) :=
      count_along_equiv e (fun p => p.1 = outside ∧ event p.2.1 p.2.2)
    _ = _ := fixed_outside_slice_count outside
      (fun _ (p : Atom × (Fin (2 * half) → LabelTreeSample half Atom inner)) => event p.1 p.2)

theorem actual_parent_label_conditioned_total {half inner d : Nat} {Atom : Type} [Fintype Atom]
    (loc : FixedRateLocation half (inner + 1) d) (outside : OutsideLabelSample Atom loc) :
    countWhere (fun sample : LabelTreeSample half Atom d => (splitLabelSample loc sample).1 = outside) =
      Fintype.card Atom * Fintype.card (Fin (2 * half) → LabelTreeSample half Atom inner) := by
  have h := actual_parent_label_conditioned_fibre loc outside (fun _ _ => True)
  simp only [and_true, countWhere_true, Fintype.card_prod] at h
  exact h

/-- In that actual slice, every parent atom is counted with the full
number of finer-label choices. In particular Atom=Fin kappa→Fin R gives
the R^kappa parent-vector denominator before resource/success filtering. -/
theorem actual_parent_label_conditioned_marginal {half inner d : Nat} {Atom : Type} [Fintype Atom]
    (loc : FixedRateLocation half (inner + 1) d) (outside : OutsideLabelSample Atom loc)
    (P : Atom → Prop) :
    countWhere (fun sample : LabelTreeSample half Atom d =>
      let pieces := splitLabelSample loc sample
      pieces.1 = outside ∧ P pieces.2.1) =
      countWhere P * Fintype.card (Fin (2 * half) → LabelTreeSample half Atom inner) := by
  exact (actual_parent_label_conditioned_fibre loc outside (fun atom _ => P atom)).trans
    (full_projection_product_count P)

end TwoTapes.WindowList
