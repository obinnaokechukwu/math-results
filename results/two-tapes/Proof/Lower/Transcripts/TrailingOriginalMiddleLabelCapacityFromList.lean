module

public import TrailingOriginalMiddleTriangleWindowCount
public import DecoderWindowCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.BalancedRateWindows TwoTapes.WindowList TwoTapes.DecoderWindowCore
open scoped BigOperators

/-- Match the original word at the actual triangle start belonging to
this one coordinate and this one parent label. -/
def trailingOriginalMiddleCoordinateMatches
    {κ N r : Nat} (decode : Decoder κ) (m : Nat) (i : Fin κ)
    (description : List Bool) (descCap adviceCap errorCap a scale before base j : Nat)
    (word : Fin N → Bool) (label : Fin r) : Prop :=
  coreMatchesWindow decode m i description descCap adviceCap errorCap (List.ofFn word)
    (labelWindowStart before (4 * a) scale base j label.val)

private theorem original_middle_count_mono {A : Type} [Fintype A] {P Q : A → Prop}
    (h : ∀ x, P x → Q x) : countWhere P ≤ countWhere Q := by
  classical
  let f : {x : A // P x} → {x : A // Q x} := fun x => ⟨x.val, h x.val x.property⟩
  rw [countWhere_eq_card P _, countWhere_eq_card Q _]
  apply Fintype.card_le_of_injective f
  intro x y heq
  exact Subtype.ext (congrArg (fun z : {x : A // Q x} => z.val) heq)

/-- One literal original fixed-outside packet is used for the entire
label vector. For a returned key, the absence of a list of actual
disjoint matching windows limits each coordinate; take the product
only within that key and the finite union over keys afterward. -/
theorem trailing_original_middle_label_vector_capacity
    {κ N r p : Nat} {Finer : Type}
    (decode : Decoder κ) (m descCap adviceCap errorCap a scale j listLength : Nat)
    (before base : Fin κ → Nat) (words : Fin κ → Fin N → Bool)
    (family : Option (Fin p → Fin (2 * (4 * a) + 3)) → Option (List Bool))
    (hit : (Fin κ → Fin r) → Finer → Prop)
    (geometry : m / 16 = a * scale) (middleLo : a ≤ j) (middleHi : j < 3 * a)
    (noList : ∀ key description (i : Fin κ), family key = some description →
      ¬ ∃ windows : Fin listLength → WindowStart N (m / 16),
        DisjointWindows windows ∧ ∀ k,
          coreMatchesWindow decode m i description descCap adviceCap errorCap
            (List.ofFn (words i)) (windows k).val.val)
    (attaches : ∀ labels finer, hit labels finer → ∃ key description,
      family key = some description ∧ ∀ i,
        trailingOriginalMiddleCoordinateMatches decode m i description
          descCap adviceCap errorCap a scale (before i) (base i) j (words i) (labels i)) :
    countWhere (fun labels : Fin κ → Fin r => ∃ finer, hit labels finer) ≤
      ((2 * (4 * a) + 3) ^ p + 1) * listLength ^ κ := by
  classical
  let Atom := Fin κ → Fin r
  let Key := Option (Fin p → Fin (2 * (4 * a) + 3))
  let ok (description : List Bool) (i : Fin κ) (label : Fin r) :=
    trailingOriginalMiddleCoordinateMatches decode m i description
      descCap adviceCap errorCap a scale (before i) (base i) j (words i) label
  have labelBound (key : Key) (description : List Bool) (i : Fin κ)
      (found : family key = some description) :
      countWhere (ok description i) ≤ listLength := by
    by_cases small : countWhere (ok description i) ≤ listLength
    · exact small
    · have enough : listLength ≤ Fintype.card {l : Fin r // ok description i l} := by
        rw [← countWhere_eq_card (ok description i) _]
        exact Nat.le_of_lt (Nat.lt_of_not_ge small)
      let enum := Fintype.equivFin {l : Fin r // ok description i l}
      let pick (k : Fin listLength) : {l : Fin r // ok description i l} :=
        enum.symm (Fin.castLE enough k)
      let label (k : Fin listLength) := (pick k).val.val
      have distinct : Function.Injective label := by
        intro x y same
        have picks : pick x = pick y := Subtype.ext (Fin.ext same)
        have codes : Fin.castLE enough x = Fin.castLE enough y :=
          enum.symm.injective picks
        exact Fin.ext (congrArg (fun t => t.val) codes)
      let start (k : Fin listLength) :=
        labelWindowStart (before i) (4 * a) scale (base i) j (label k)
      have observed (k : Fin listLength) :
          coreMatchesWindow decode m i description descCap adviceCap errorCap
            (List.ofFn (words i)) (start k) :=
        (pick k).property
      have within (k : Fin listLength) : start k < N ∧ start k + m / 16 ≤ N := by
        have current := observed k
        exact ⟨by simpa only [List.length_ofFn] using current.2.1,
          by simpa only [List.length_ofFn] using current.2.2.1⟩
      have triangleFit (k : Fin listLength) :
          start k < N ∧ start k + a * scale ≤ N := by
        rw [← geometry]
        exact within k
      have triangle :=
        original_middle_triangle_windows_disjoint (before i) (base i) j middleLo middleHi
          label distinct triangleFit
      let windows (k : Fin listLength) : WindowStart N (m / 16) :=
        ⟨⟨start k, (within k).1⟩, (within k).2⟩
      have separated : DisjointWindows windows := by
        intro x y diff
        exact (show start x + m / 16 ≤ start y ∨ start y + m / 16 ≤ start x from by
          rw [geometry]
          exact @triangle x y diff)
      exact False.elim (noList key description i found
        ⟨windows, separated, fun k => observed k⟩)
  let covered (key : Key) (labels : Atom) : Prop :=
    ∃ description, family key = some description ∧ ∀ i, ok description i (labels i)
  have packetBound (key : Key) : countWhere (covered key) ≤ listLength ^ κ := by
    cases found : family key with
    | none =>
      let _ : IsEmpty {x : Atom // covered key x} := ⟨fun x => by
        obtain ⟨description, returned, _⟩ := x.property
        have impossible : none = some description := found.symm.trans returned
        cases impossible⟩
      calc
        countWhere (covered key) = 0 :=
          (countWhere_eq_card (covered key) _).trans Fintype.card_eq_zero
        _ ≤ _ := Nat.zero_le _
    | some description =>
      have same : countWhere (covered key) =
          countWhere (fun labels : Atom => ∀ i, ok description i (labels i)) := by
        apply countWhere_congr
        intro labels
        constructor
        · rintro ⟨other, returned, all⟩
          have exactDescription : other = description :=
            Option.some.inj (returned.symm.trans found)
          simpa only [exactDescription] using all
        · intro all
          exact ⟨description, found, all⟩
      calc
        countWhere (covered key) = ∏ i, countWhere (ok description i) :=
          same.trans (original_parent_label_box_count (ok description))
        _ ≤ ∏ _i : Fin κ, listLength :=
          Finset.prod_le_prod (fun i _ => labelBound key description i found)
        _ = _ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have physicalToPackets : ∀ labels : Atom, (∃ finer, hit labels finer) →
      ∃ key : Key, covered key labels := by
    rintro labels ⟨finer, event⟩
    obtain ⟨key, description, returned, all⟩ := attaches labels finer event
    exact ⟨key, description, returned, all⟩
  have keyCard : Fintype.card Key = (2 * (4 * a) + 3) ^ p + 1 := by
    dsimp only [Key]
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin]
  calc
    countWhere (fun labels : Atom => ∃ finer, hit labels finer) ≤
        countWhere (fun labels : Atom => ∃ key : Key, covered key labels) :=
      original_middle_count_mono physicalToPackets
    _ ≤ ∑ key : Key, countWhere (covered key) := countWhere_exists_le covered
    _ ≤ ∑ _key : Key, listLength ^ κ := Finset.sum_le_sum (fun key _ => packetBound key)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, keyCard]

end TwoTapes.TrailingInput
