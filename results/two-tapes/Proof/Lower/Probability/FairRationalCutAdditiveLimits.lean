module

public import FairRationalCutCore

@[expose] public section

namespace FairRationalCut

private theorem lt_trans_cut {a b c : Rat} (h : a < b) (g : b < c) : a < c :=
  Rat.not_le.mp fun k => (Rat.not_le.mpr g) (Rat.le_trans k (Rat.le_of_lt h))

theorem add_lower_iff (a b : Cut) (q : Rat) :
    (add a b).lower q ↔ ∃ x y, a.lower x ∧ b.lower y ∧ q < x+y := by
  constructor
  · intro h
    cases h with
    | inl neg =>
      obtain ⟨x, qx, xneg⟩ := between neg
      have hsub : q-x < 0 := Rat.sub_lt_iff.mpr (by simpa only [Rat.zero_add] using qx)
      obtain ⟨y, qy, yneg⟩ := between hsub
      exact ⟨x, y, a.neg_mem xneg, b.neg_mem yneg,
        by simpa only [Rat.add_comm y x] using Rat.sub_lt_iff.mp qy⟩
    | inr hxy => exact hxy
  · exact Or.inr

theorem add_comm (a b : Cut) : add a b = add b a := by
  apply ext
  intro q
  rw [add_lower_iff, add_lower_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    exact ⟨y, x, hy, hx, by simpa only [Rat.add_comm x y] using hq⟩
  · rintro ⟨y, x, hy, hx, hq⟩
    exact ⟨x, y, hx, hy, by simpa only [Rat.add_comm y x] using hq⟩

theorem add_zero_right (a : Cut) : add a zero = a := by
  apply ext
  intro q
  rw [add_lower_iff]
  constructor
  · rintro ⟨x, y, hx, hy, hq⟩
    have hy0 : y < 0 := hy
    have below : x+y < x := by
      simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := x)).2 hy0
    exact a.down (Rat.le_of_lt (lt_trans_cut hq below)) hx
  · intro hq
    obtain ⟨x, qx, hx⟩ := a.rounded hq
    have minus : q-x < 0 := Rat.sub_lt_iff.mpr (by simpa only [Rat.zero_add] using qx)
    obtain ⟨y, qy, yneg⟩ := between minus
    exact ⟨x, y, hx, yneg, by simpa only [Rat.add_comm y x] using Rat.sub_lt_iff.mp qy⟩

theorem add_zero_left (a : Cut) : add zero a = a := by
  rw [add_comm zero a, add_zero_right]

theorem add_assoc (a b c : Cut) : add (add a b) c = add a (add b c) := by
  apply ext
  intro q
  constructor
  · intro h
    obtain ⟨u, z, hu, hz, hq⟩ := (add_lower_iff (add a b) c q).mp h
    obtain ⟨x, y, hx, hy, hxy⟩ := (add_lower_iff a b u).mp hu
    have triple : q < x+(y+z) := by
      rw [← Rat.add_assoc]
      exact lt_trans_cut hq ((Rat.add_lt_add_right (c := z)).2 hxy)
    have minus : q-x < y+z := Rat.sub_lt_iff.mpr (by
      simpa only [Rat.add_comm (y+z) x] using triple)
    obtain ⟨v, qv, hv⟩ := between minus
    exact (add_lower_iff a (add b c) q).mpr
      ⟨x, v, hx, (add_lower_iff b c v).mpr ⟨y,z,hy,hz,hv⟩,
        by simpa only [Rat.add_comm v x] using Rat.sub_lt_iff.mp qv⟩
  · intro h
    obtain ⟨x, v, hx, hv, hq⟩ := (add_lower_iff a (add b c) q).mp h
    obtain ⟨y, z, hy, hz, hyz⟩ := (add_lower_iff b c v).mp hv
    have triple : q < (x+y)+z := by
      rw [Rat.add_assoc]
      exact lt_trans_cut hq ((Rat.add_lt_add_left (c := x)).2 hyz)
    obtain ⟨u, qu, hu⟩ := between (Rat.sub_lt_iff.mpr triple)
    exact (add_lower_iff (add a b) c q).mpr
      ⟨u, z, (add_lower_iff a b u).mpr ⟨x,y,hx,hy,hu⟩, hz, Rat.sub_lt_iff.mp qu⟩

/-- Preservation of a nonempty arbitrary supremum when adding a fixed
nonnegative cut. No continuity-of-measure theorem appears here. -/
theorem add_iSup_left {ι : Type u} (i₀ : ι) (f : ι → Cut) (b : Cut) :
    add (iSup f) b = iSup (fun i => add (f i) b) := by
  apply ext
  intro q
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hq⟩ := (add_lower_iff (iSup f) b q).mp h
    have chosen : ∃ i, (f i).lower x := by
      cases hx with
      | inl neg => exact ⟨i₀,(f i₀).neg_mem neg⟩
      | inr at_i => exact at_i
    obtain ⟨i, hi⟩ := chosen
    exact le_iSup (fun i => add (f i) b) i q
      ((add_lower_iff (f i) b q).mpr ⟨x,y,hi,hy,hq⟩)
  · exact iSup_le (fun i => add (f i) b) (add (iSup f) b)
      (fun i => add_mono (le_iSup f i) (fun _ h => h)) q

/-- Two monotone sequences of payments may use a single common finite
prefix. This is the additive step required for splitting covers. -/
theorem add_iSup_nat_common (f g : Nat → Cut)
    (hf : ∀ i j, i ≤ j → f i ≤ f j) (hg : ∀ i j, i ≤ j → g i ≤ g j) :
    add (iSup f) (iSup g) = iSup (fun i => add (f i) (g i)) := by
  apply ext
  intro q
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hq⟩ := (add_lower_iff (iSup f) (iSup g) q).mp h
    have left : ∃ i, (f i).lower x := by
      cases hx with
      | inl neg => exact ⟨0,(f 0).neg_mem neg⟩
      | inr yes => exact yes
    have right : ∃ j, (g j).lower y := by
      cases hy with
      | inl neg => exact ⟨0,(g 0).neg_mem neg⟩
      | inr yes => exact yes
    obtain ⟨i, hi⟩ := left
    obtain ⟨j, hj⟩ := right
    let k := max i j
    exact le_iSup (fun n => add (f n) (g n)) k q
      ((add_lower_iff (f k) (g k) q).mpr ⟨x, y,
        hf i k (Nat.le_max_left i j) x hi,
        hg j k (Nat.le_max_right i j) y hj, hq⟩)
  · exact iSup_le (fun i => add (f i) (g i)) (add (iSup f) (iSup g))
      (fun i => add_mono (le_iSup f i) (le_iSup g i)) q

end FairRationalCut
