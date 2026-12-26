module

public import Init.Data.Rat.Lemmas

@[expose] public section

namespace FairRationalCut

private theorem le_lt {a b c : Rat} (h : a ≤ b) (g : b < c) : a < c :=
  Rat.not_le.mp (fun k => (Rat.not_le.mpr g) (Rat.le_trans k h))

private theorem lt_le {a b c : Rat} (h : a < b) (g : b ≤ c) : a < c :=
  Rat.not_le.mp (fun k => (Rat.not_le.mpr h) (Rat.le_trans g k))

private theorem lt_lt {a b c : Rat} (h : a < b) (g : b < c) : a < c :=
  le_lt (Rat.le_of_lt h) g

private theorem double (a : Rat) : a * 2 = a + a := by
  have two : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  rw [two]
  simp only [Rat.mul_add, Rat.mul_one]

/-- Density is paid by a literal rational midpoint, not a completion axiom. -/
theorem between {a b : Rat} (h : a < b) : ∃ r : Rat, a < r ∧ r < b := by
  have two : (0 : Rat) < 2 := by decide
  refine ⟨(a+b)/2, (Rat.lt_div_iff two).2 ?_, (Rat.div_lt_iff two).2 ?_⟩
  · rw [double]
    exact (Rat.add_lt_add_left (c := a)).2 h
  · rw [double]
    exact (Rat.add_lt_add_right (c := b)).2 h

/-- Nonnegative extended rational lower cut. The cut may hold all
rationals (infinity). The cut at zero holds exactly negative rationals. -/
structure Cut where
  lower : Rat → Prop
  neg_mem : ∀ {q}, q < 0 → lower q
  down : ∀ {q r}, q ≤ r → lower r → lower q
  rounded : ∀ {q}, lower q → ∃ r, q < r ∧ lower r

instance : LE Cut := ⟨fun a b => ∀ q, a.lower q → b.lower q⟩

theorem ext {a b : Cut} (h : ∀ q, a.lower q ↔ b.lower q) : a = b := by
  cases a with
  | mk a ha da ra =>
    cases b with
    | mk b hb db rb =>
      have same : a = b := funext fun q => propext (h q)
      subst b
      rfl

def ofRat (a : Rat) (ha : 0 ≤ a) : Cut where
  lower := fun q => q < a
  neg_mem := fun h => Rat.not_le.mp (fun k => (Rat.not_le.mpr h) (Rat.le_trans ha k))
  down := fun h g => Rat.not_le.mp (fun k => (Rat.not_le.mpr g) (Rat.le_trans k h))
  rounded := fun h => between h

def zero : Cut := ofRat 0 Rat.le_refl

def top : Cut where
  lower := fun _ => True
  neg_mem := fun _ => True.intro
  down := fun _ _ => True.intro
  rounded := by
    intro q _
    have one : (0 : Rat) < 1 := by decide
    refine ⟨q + 1, ?_, True.intro⟩
    simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := q)).2 one

theorem zero_le (a : Cut) : zero ≤ a := fun _ h => a.neg_mem h

theorem le_top (a : Cut) : a ≤ top := fun _ _ => True.intro

theorem ofRat_le_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofRat a ha ≤ ofRat b hb ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · exact False.elim (Rat.lt_irrefl (h b (Rat.not_le.mp hab)))
  · intro h q hq
    exact lt_le hq h

/-- Arbitrary suprema, including the empty supremum. -/
def iSup {ι : Type u} (f : ι → Cut) : Cut where
  lower := fun q => q < 0 ∨ ∃ i, (f i).lower q
  neg_mem := Or.inl
  down := by
    intro q r h hr
    cases hr with
    | inl neg => exact Or.inl (le_lt h neg)
    | inr some => obtain ⟨i, hit⟩ := some; exact Or.inr ⟨i, (f i).down h hit⟩
  rounded := by
    intro q hq
    cases hq with
    | inl neg => obtain ⟨r, qr, neg'⟩ := between neg; exact ⟨r, qr, Or.inl neg'⟩
    | inr some =>
      obtain ⟨i, hit⟩ := some
      obtain ⟨r, qr, hr⟩ := (f i).rounded hit
      exact ⟨r, qr, Or.inr ⟨i, hr⟩⟩

theorem le_iSup {ι : Type u} (f : ι → Cut) (i : ι) : f i ≤ iSup f :=
  fun _ h => Or.inr ⟨i, h⟩

theorem iSup_le {ι : Type u} (f : ι → Cut) (x : Cut)
    (h : ∀ i, f i ≤ x) : iSup f ≤ x := by
  intro q hq
  cases hq with
  | inl neg => exact x.neg_mem neg
  | inr some => obtain ⟨i, hit⟩ := some; exact h i q hit

/-- Arbitrary infima must round the pointwise intersection. -/
def iInf {ι : Type u} (f : ι → Cut) : Cut where
  lower := fun q => ∃ r, q < r ∧ ∀ i, (f i).lower r
  neg_mem := by
    intro q h
    obtain ⟨r, hqr, hr⟩ := between h
    exact ⟨r, hqr, fun i => (f i).neg_mem hr⟩
  down := by
    intro q r h hr
    obtain ⟨v, rv, hv⟩ := hr
    exact ⟨v, le_lt h rv, hv⟩
  rounded := by
    intro q hq
    obtain ⟨r, hqr, hr⟩ := hq
    obtain ⟨v, qv, vr⟩ := between hqr
    exact ⟨v, qv, r, vr, hr⟩

theorem iInf_le {ι : Type u} (f : ι → Cut) (i : ι) : iInf f ≤ f i := by
  intro q hq
  obtain ⟨r, qr, hr⟩ := hq
  exact (f i).down (Rat.le_of_lt qr) (hr i)

theorem le_iInf {ι : Type u} (x : Cut) (f : ι → Cut)
    (h : ∀ i, x ≤ f i) : x ≤ iInf f := by
  intro q hq
  obtain ⟨r, qr, hr⟩ := x.rounded hq
  exact ⟨r, qr, fun i => h i r hr⟩

/-- Addition uses rational approximants; its order behavior will be
proved from these witnesses, never assumed as measure additivity. -/
def add (a b : Cut) : Cut where
  lower := fun q => q < 0 ∨ ∃ x y, a.lower x ∧ b.lower y ∧ q < x+y
  neg_mem := Or.inl
  down := by
    intro q r h hr
    cases hr with
    | inl neg => exact Or.inl (le_lt h neg)
    | inr some => obtain ⟨x, y, hx, hy, xy⟩ := some
                  exact Or.inr ⟨x, y, hx, hy, le_lt h xy⟩
  rounded := by
    intro q hq
    cases hq with
    | inl neg => obtain ⟨r, qr, hr⟩ := between neg; exact ⟨r, qr, Or.inl hr⟩
    | inr some => obtain ⟨x, y, hx, hy, xy⟩ := some
                  obtain ⟨r, qr, hr⟩ := between xy
                  exact ⟨r, qr, Or.inr ⟨x, y, hx, hy, hr⟩⟩

theorem add_mono {a b c d : Cut} (h : a ≤ c) (g : b ≤ d) : add a b ≤ add c d := by
  intro q hq
  cases hq with
  | inl neg => exact Or.inl neg
  | inr some =>
    obtain ⟨x, y, hx, hy, xy⟩ := some
    exact Or.inr ⟨x, y, h x hx, g y hy, xy⟩

private theorem lower_add_le {a b x y : Rat} (h : x < a) (g : y < b) : x+y < a+b :=
  lt_lt ((Rat.add_lt_add_right (c := y)).2 h)
    ((Rat.add_lt_add_left (c := a)).2 g)

/-- Embedding preserves exact rational addition, including zero.
This allows the authentic finite cover cost theorem to be consumed. -/
theorem add_ofRat {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    add (ofRat a ha) (ofRat b hb) = ofRat (a+b) (Rat.add_nonneg ha hb) := by
  apply ext
  intro q
  change (q < 0 ∨ ∃ x y : Rat, x < a ∧ y < b ∧ q < x+y) ↔ q < a+b
  constructor
  · intro h
    cases h with
    | inl neg => exact lt_le neg (Rat.add_nonneg ha hb)
    | inr some =>
      obtain ⟨x, y, hx, hy, xy⟩ := some
      exact lt_lt xy (lower_add_le hx hy)
  · intro h
    obtain ⟨x, qx, xa⟩ := between (Rat.sub_lt_iff.mpr h)
    have hx : q < x+b := Rat.sub_lt_iff.mp qx
    have hxb : q-x < b := Rat.sub_lt_iff.mpr (by simpa only [Rat.add_comm] using hx)
    obtain ⟨y, qy, yb⟩ := between hxb
    refine Or.inr ⟨x, y, xa, yb, ?_⟩
    simpa only [Rat.add_comm] using Rat.sub_lt_iff.mp qy

end FairRationalCut
