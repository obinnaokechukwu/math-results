module
public import SharpSparseBases.UnweightedComponentBound

/-! # The actual matching of full pairs and its decomposition over components -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {A : Type u} {d b k : ℕ} [DecidableEq A]
variable (w₁ w₂ : UnweightedWitness A d b k)

abbrev TestLeft (w : UnweightedWitness A d b k) := {a // a∈w.1.val}

noncomputable def fullPairMatching (C : Finset (PairTest w₁ w₂)) :
    Finset (TestLeft w₁ × TestLeft w₂) :=
  by classical exact Finset.univ.filter (fun p =>
    Sum.inl p.1∈C ∧ Sum.inr p.2∈C ∧ FullTestPair w₁ w₂ (.inl p.1) (.inr p.2))

theorem fullPairMatching_mem (C : Finset (PairTest w₁ w₂)) (p : TestLeft w₁ × TestLeft w₂) :
    p∈fullPairMatching w₁ w₂ C ↔
      Sum.inl p.1∈C ∧ Sum.inr p.2∈C ∧ FullTestPair w₁ w₂ (.inl p.1) (.inr p.2) := by
  classical
  simp [fullPairMatching]

theorem fullPairMatching_same_left (C : Finset (PairTest w₁ w₂))
    (p q : TestLeft w₁ × TestLeft w₂) (hp : p∈fullPairMatching w₁ w₂ C)
    (hq : q∈fullPairMatching w₁ w₂ C) (he : p.1=q.1) : p=q := by
  have h1 := ((fullPairMatching_mem w₁ w₂ C p).mp hp).2.2 (Fin.last d)
  have h2 := ((fullPairMatching_mem w₁ w₂ C q).mp hq).2.2 (Fin.last d)
  have h : w₂.2 (Fin.last d) p.2 = w₂.2 (Fin.last d) q.2 := by
    change w₁.2 (Fin.last d) p.1 = w₂.2 (Fin.last d) p.2 at h1
    change w₁.2 (Fin.last d) q.1 = w₂.2 (Fin.last d) q.2 at h2
    exact h1.symm.trans ((congrArg (w₁.2 (Fin.last d)) he).trans h2)
  exact Prod.ext he ((w₂.2 (Fin.last d)).injective h)

theorem fullPairMatching_same_right (C : Finset (PairTest w₁ w₂))
    (p q : TestLeft w₁ × TestLeft w₂) (hp : p∈fullPairMatching w₁ w₂ C)
    (hq : q∈fullPairMatching w₁ w₂ C) (he : p.2=q.2) : p=q := by
  have h1 := ((fullPairMatching_mem w₁ w₂ C p).mp hp).2.2 (Fin.last d)
  have h2 := ((fullPairMatching_mem w₁ w₂ C q).mp hq).2.2 (Fin.last d)
  have h : w₁.2 (Fin.last d) p.1 = w₁.2 (Fin.last d) q.1 := by
    change w₁.2 (Fin.last d) p.1 = w₂.2 (Fin.last d) p.2 at h1
    change w₁.2 (Fin.last d) q.1 = w₂.2 (Fin.last d) q.2 at h2
    exact h1.trans ((congrArg (w₂.2 (Fin.last d)) he).trans h2.symm)
  exact Prod.ext ((w₁.2 (Fin.last d)).injective h) he

theorem fullPairMatching_empty_of_nofull (C : Finset (PairTest w₁ w₂))
    (h : ∀ t∈C,∀ q∈C,t≠q→¬FullTestPair w₁ w₂ t q) :
    fullPairMatching w₁ w₂ C = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h1,h2,h3⟩ := (fullPairMatching_mem w₁ w₂ C p).mp hp
  exact h _ h1 _ h2 (by simp) h3

theorem fullPairMatching_singleton_pair (a : TestLeft w₁) (c : TestLeft w₂)
    (h : FullTestPair w₁ w₂ (.inl a) (.inr c)) :
    fullPairMatching w₁ w₂ {Sum.inl a,Sum.inr c} = {(a,c)} := by
  classical
  ext p
  rw [fullPairMatching_mem]
  constructor
  · rintro ⟨hp,hq,_⟩
    have ha := (Finset.mem_insert.mp hp).resolve_right (by simp)
    have hc := Finset.mem_singleton.mp ((Finset.mem_insert.mp hq).resolve_left (by simp))
    exact Finset.mem_singleton.mpr (Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hc))
  · intro hp
    have he := Finset.mem_singleton.mp hp
    subst p
    exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩

/-- Every distinct full pair is cross-witness, with one unique left and right test. -/
theorem fullPair_orient {t q : PairTest w₁ w₂} (hne : t≠q) (h : FullTestPair w₁ w₂ t q) :
    ∃ a : TestLeft w₁, ∃ c : TestLeft w₂, ({t,q}:Finset (PairTest w₁ w₂)) =
      {Sum.inl a,Sum.inr c} ∧ FullTestPair w₁ w₂ (.inl a) (.inr c) := by
  cases t with
  | inl a =>
    cases q with
    | inl c => exact (hne (congrArg Sum.inl ((w₁.2 (Fin.last d)).injective (h (Fin.last d))))).elim
    | inr c => exact ⟨a,c,rfl,h⟩
  | inr c =>
    cases q with
    | inr a => exact (hne (congrArg Sum.inr ((w₂.2 (Fin.last d)).injective (h (Fin.last d))))).elim
    | inl a => exact ⟨a,c,Finset.pair_comm _ _,fun i => (h i).symm⟩

omit [DecidableEq A] in
/-- An isolated test cannot supply any shared slot. -/
theorem sharedSlots_singleton (t : PairTest w₁ w₂) :
    sharedSlots (pairTestSlots w₁ w₂) {t} = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  have hh := Finset.card_filter_le ({t}:Finset (PairTest w₁ w₂)) (fun q => i∈pairTestSlots w₁ w₂ q)
  simp [slotEndpoints] at h
  simp at hh
  omega

/-- A full pair shares exactly the d_total slots used by one test. -/
theorem sharedSlots_fullPair (a : TestLeft w₁) (c : TestLeft w₂)
    (h : FullTestPair w₁ w₂ (.inl a) (.inr c)) :
    sharedSlots (pairTestSlots w₁ w₂) {Sum.inl a,Sum.inr c} =
      pairTestSlots w₁ w₂ (.inl a) := by
  classical
  ext i
  rw [fullPair_slots_eq w₁ w₂ h]
  by_cases hi : i∈pairTestSlots w₁ w₂ (.inr c)
  · have hl : i∈pairTestSlots w₁ w₂ (.inl a) := fullPair_slots_eq w₁ w₂ h ▸ hi
    have he : slotEndpoints (pairTestSlots w₁ w₂) {Sum.inl a,Sum.inr c} i = {Sum.inl a,Sum.inr c} := by
      ext t; simp only [slotEndpoints,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · exact And.left
      · intro ht; rcases ht with ht|ht
        · subst t; exact ⟨Or.inl rfl,hl⟩
        · subst t; exact ⟨Or.inr rfl,hi⟩
    simp only [sharedSlots,Finset.mem_filter,Finset.mem_univ,true_and,he,hi,iff_true]
    simp
  · have hl : i∉pairTestSlots w₁ w₂ (.inl a) := fullPair_slots_eq w₁ w₂ h ▸ hi
    have he : slotEndpoints (pairTestSlots w₁ w₂) {Sum.inl a,Sum.inr c} i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht,hslot⟩ := Finset.mem_filter.mp ht
      rcases Finset.mem_insert.mp ht with ht|ht
      · subst t; exact hl hslot
      · have ht' := Finset.mem_singleton.mp ht; subst t; exact hi hslot
    simp [sharedSlots,he,hi]

theorem fullPairMatching_union (A' B' : Finset (PairTest w₁ w₂))
    (hS : Disjoint (usedSlots (pairTestSlots w₁ w₂) A') (usedSlots (pairTestSlots w₁ w₂) B')) :
    fullPairMatching w₁ w₂ (A'∪B') = fullPairMatching w₁ w₂ A' ∪ fullPairMatching w₁ w₂ B' := by
  classical
  ext p
  simp only [fullPairMatching_mem,Finset.mem_union]
  constructor
  · rintro ⟨hl,hr,hfull⟩
    have hlast := hfull (Fin.last d)
    rcases hl with hl|hl <;> rcases hr with hr|hr
    · exact Or.inl ⟨hl,hr,hfull⟩
    · exfalso
      have ha := Finset.mem_biUnion.mpr ⟨_,hl,pairTestSlots_inr_mem w₁ w₂ (.inl p.1)⟩
      have hb := Finset.mem_biUnion.mpr ⟨_,hr,pairTestSlots_inr_mem w₁ w₂ (.inr p.2)⟩
      exact Finset.disjoint_left.mp hS ha (hlast ▸ hb)
    · exfalso
      have ha := Finset.mem_biUnion.mpr ⟨_,hr,pairTestSlots_inr_mem w₁ w₂ (.inr p.2)⟩
      have hb := Finset.mem_biUnion.mpr ⟨_,hl,pairTestSlots_inr_mem w₁ w₂ (.inl p.1)⟩
      exact Finset.disjoint_left.mp hS ha (hlast ▸ hb)
    · exact Or.inr ⟨hl,hr,hfull⟩
  · rintro (⟨hl,hr,h⟩|⟨hl,hr,h⟩)
    · exact ⟨Or.inl hl,Or.inl hr,h⟩
    · exact ⟨Or.inr hl,Or.inr hr,h⟩

theorem fullPairMatching_disjoint (A' B' : Finset (PairTest w₁ w₂))
    (h : Disjoint A' B') :
    Disjoint (fullPairMatching w₁ w₂ A') (fullPairMatching w₁ w₂ B') := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact Finset.disjoint_left.mp h ((fullPairMatching_mem w₁ w₂ _ _).mp hp).1
    ((fullPairMatching_mem w₁ w₂ _ _).mp hq).1

end SharpSparseBases
