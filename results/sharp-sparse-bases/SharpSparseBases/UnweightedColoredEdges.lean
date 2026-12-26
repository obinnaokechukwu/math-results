module
public import SharpSparseBases.UnweightedJointBound
public import SharpSparseBases.WitnessAxisPattern

/-! # Coincidence patterns identify exactly the coloured shared slots -/
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u
variable {A : Type u} {d b k : ℕ} [DecidableEq A]
variable (w₁ w₂ : UnweightedWitness A d b k)

def allFullPairs {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {n : ℕ}
    (E : Finset (Fin n×(U×V))) : Finset (U×V) :=
  Finset.univ.filter fun p => ∀ i,(i,p)∈E

theorem fullPairMatching_eq_allFullPairs :
    fullPairMatching w₁ w₂ Finset.univ = allFullPairs (coloredOverlap w₁.2 w₂.2) := by
  classical
  ext p
  simp only [fullPairMatching_mem,Finset.mem_univ,true_and,allFullPairs,Finset.mem_filter,
    coloredOverlap,FullTestPair,pairTestPosition]

/-- Map each actual colored edge to the physical shared draw. -/
def coloredEdgeSlot (p : Fin (d+1)×(TestLeft w₁ × TestLeft w₂)) : DrawSlot d b :=
  if h : p.1=Fin.last d then .inr (w₁.2 p.1 p.2.1)
  else .inl (⟨p.1.val,by
      have hh : p.1.val≠d := fun hh => h (Fin.ext hh)
      omega⟩,w₁.2 p.1 p.2.1)

omit [DecidableEq A] in
theorem coloredEdgeSlot_last (p : TestLeft w₁ × TestLeft w₂) :
    coloredEdgeSlot w₁ w₂ (Fin.last d,p) = .inr (w₁.2 (Fin.last d) p.1) := by
  simp [coloredEdgeSlot]

omit [DecidableEq A] in
theorem coloredEdgeSlot_middle (i : Fin d) (p : TestLeft w₁ × TestLeft w₂) :
    coloredEdgeSlot w₁ w₂ (i.castSucc,p) = .inl (i,w₁.2 i.castSucc p.1) := by
  simp [coloredEdgeSlot,Fin.castSucc_ne_last]

omit [DecidableEq A] in
theorem coloredEdgeSlot_injective_on :
    Set.InjOn (coloredEdgeSlot w₁ w₂) (coloredOverlap w₁.2 w₂.2 : Set _) := by
  classical
  intro p hp q hq he
  obtain ⟨i,a,c⟩ := p
  obtain ⟨j,a',c'⟩ := q
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  change w₁.2 i a=w₂.2 i c at hp'
  change w₁.2 j a'=w₂.2 j c' at hq'
  by_cases hi : i=Fin.last d <;> by_cases hj : j=Fin.last d
  · subst i; subst j
    rw [coloredEdgeSlot_last,coloredEdgeSlot_last] at he
    have ha := (w₁.2 (Fin.last d)).injective (Sum.inr.inj he)
    change a=a' at ha
    have hc := (w₂.2 (Fin.last d)).injective (hp'.symm.trans (ha ▸ hq'))
    exact Prod.ext rfl (Prod.ext ha hc)
  · subst i
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    rw [coloredEdgeSlot_last,coloredEdgeSlot_middle] at he
    contradiction
  · subst j
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [coloredEdgeSlot_middle,coloredEdgeSlot_last] at he
    contradiction
  · obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    rw [coloredEdgeSlot_middle,coloredEdgeSlot_middle] at he
    have hij := congrArg Prod.fst (Sum.inl.inj he)
    change i=j at hij
    subst j
    have ha := (w₁.2 i.castSucc).injective (congrArg Prod.snd (Sum.inl.inj he))
    change a=a' at ha
    have hc := (w₂.2 i.castSucc).injective (hp'.symm.trans (ha ▸ hq'))
    exact Prod.ext rfl (Prod.ext ha hc)

/-- Actual colored equality edges are in bijection with the physical shared slots. -/
theorem coloredEdgeSlot_image :
    (coloredOverlap w₁.2 w₂.2).image (coloredEdgeSlot w₁ w₂) =
      sharedSlots (pairTestSlots w₁ w₂) Finset.univ := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨⟨i,a,c⟩,hp,rfl⟩ := Finset.mem_image.mp hs
    have he := (Finset.mem_filter.mp hp).2
    change w₁.2 i a=w₂.2 i c at he
    have hL : coloredEdgeSlot w₁ w₂ (i,a,c)∈pairTestSlots w₁ w₂ (.inl a) := by
      by_cases hi:i=Fin.last d
      · subst i; rw [coloredEdgeSlot_last]; exact pairTestSlots_inr_mem w₁ w₂ (.inl a)
      · obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        rw [coloredEdgeSlot_middle]; exact pairTestSlots_inl_mem w₁ w₂ (.inl a) i
    have hR : coloredEdgeSlot w₁ w₂ (i,a,c)∈pairTestSlots w₁ w₂ (.inr c) := by
      by_cases hi:i=Fin.last d
      · subst i; rw [coloredEdgeSlot_last]; exact (pairTestSlots_inr_iff w₁ w₂ (.inr c) _).mpr he
      · obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        rw [coloredEdgeSlot_middle]; exact (pairTestSlots_inl_iff w₁ w₂ (.inr c) i _).mpr he
    have hsub : ({Sum.inl a,Sum.inr c}:Finset (PairTest w₁ w₂)) ⊆
        slotEndpoints (pairTestSlots w₁ w₂) Finset.univ (coloredEdgeSlot w₁ w₂ (i,a,c)) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with ht|ht
      · subst t; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩
      · have hh := Finset.mem_singleton.mp ht; subst t
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using Finset.card_le_card hsub⟩
  · intro hs
    have hc := sharedSlots_card_endpoint (pairTestSlots w₁ w₂) Finset.univ
       (pairTest_degree_two w₁ w₂ _) hs
    obtain ⟨t,q,hne,hset⟩ := Finset.card_eq_two.mp hc
    have ht : s∈pairTestSlots w₁ w₂ t := (Finset.mem_filter.mp
      (show t∈slotEndpoints (pairTestSlots w₁ w₂) Finset.univ s by rw [hset]; simp)).2
    have hq : s∈pairTestSlots w₁ w₂ q := (Finset.mem_filter.mp
      (show q∈slotEndpoints (pairTestSlots w₁ w₂) Finset.univ s by rw [hset]; simp)).2
    have hmake (a : TestLeft w₁) (c : TestLeft w₂)
        (ha : s∈pairTestSlots w₁ w₂ (.inl a)) (hc : s∈pairTestSlots w₁ w₂ (.inr c)) :
        s∈(coloredOverlap w₁.2 w₂.2).image (coloredEdgeSlot w₁ w₂) := by
      cases s with
      | inl p =>
        obtain ⟨i,j⟩ := p
        have h1 := (pairTestSlots_inl_iff w₁ w₂ (.inl a) i j).mp ha
        have h2 := (pairTestSlots_inl_iff w₁ w₂ (.inr c) i j).mp hc
        refine Finset.mem_image.mpr ⟨(i.castSucc,a,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.symm.trans h2⟩,?_⟩
        rw [coloredEdgeSlot_middle]
        exact congrArg Sum.inl (Prod.ext rfl h1.symm)
      | inr j =>
        have h1 := (pairTestSlots_inr_iff w₁ w₂ (.inl a) j).mp ha
        have h2 := (pairTestSlots_inr_iff w₁ w₂ (.inr c) j).mp hc
        refine Finset.mem_image.mpr ⟨(Fin.last d,a,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.symm.trans h2⟩,?_⟩
        rw [coloredEdgeSlot_last]
        exact congrArg Sum.inr h1.symm
    cases t with
    | inl a =>
      cases q with
      | inl c => exact (hne (congrArg Sum.inl (pairTest_same_left_unique w₁ w₂ a c s ht hq))).elim
      | inr c => exact hmake a c ht hq
    | inr c =>
      cases q with
      | inr a => exact (hne (congrArg Sum.inr (pairTest_same_right_unique w₁ w₂ c a s ht hq))).elim
      | inl a => exact hmake a c hq ht

theorem sharedSlots_eq_coloredOverlap_card :
    (sharedSlots (pairTestSlots w₁ w₂) Finset.univ).card = (coloredOverlap w₁.2 w₂.2).card := by
  rw [←coloredEdgeSlot_image,Finset.card_image_of_injOn (coloredEdgeSlot_injective_on w₁ w₂)]

end SharpSparseBases
