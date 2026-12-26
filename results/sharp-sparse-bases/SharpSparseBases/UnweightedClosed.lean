module
public import SharpSparseBases.UnweightedFullPair
public import SharpSparseBases.WitnessEdgeCount

/-! # Closed bipartite overlap components have at least four tests unless full pairs -/
@[expose] public section
namespace SharpSparseBases
universe u
variable {A : Type u} {d b k : ℕ} [DecidableEq A]
variable (w₁ w₂ : UnweightedWitness A d b k)

/-- Closed means every used slot has a second endpoint within the component. -/
def ClosedPairComponent (C : Finset (PairTest w₁ w₂)) : Prop :=
  ∀ t∈C,pairTestSlots w₁ w₂ t ⊆ sharedSlots (pairTestSlots w₁ w₂) C

theorem closed_has_partner (C : Finset (PairTest w₁ w₂))
    (hC : ClosedPairComponent w₁ w₂ C) (t : PairTest w₁ w₂) (ht : t∈C)
    (s : DrawSlot d b) (hs : s∈pairTestSlots w₁ w₂ t) :
    ∃ q∈C, q≠t ∧ s∈pairTestSlots w₁ w₂ q := by
  classical
  have htwo : 2 ≤ (slotEndpoints (pairTestSlots w₁ w₂) C s).card :=
    (Finset.mem_filter.mp (hC t ht hs)).2
  by_contra! h
  have hone : (slotEndpoints (pairTestSlots w₁ w₂) C s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hex : x=t := by by_contra hne; exact h x hx'.1 hne hx'.2
    have hey : y=t := by by_contra hne; exact h y hy'.1 hne hy'.2
    exact hex.trans hey.symm
  omega

/-- In a closed two-test component, sharing every slot forces a full pair. -/
theorem closed_two_full (C : Finset (PairTest w₁ w₂)) (hC : ClosedPairComponent w₁ w₂ C)
    (t q : PairTest w₁ w₂) (_htq : t≠q) (hC' : C={t,q}) :
    FullTestPair w₁ w₂ t q := by
  classical
  have ht : t∈C := by simp [hC']
  have hshare (s : DrawSlot d b) (hs : s∈pairTestSlots w₁ w₂ t) : s∈pairTestSlots w₁ w₂ q := by
    obtain ⟨r,hr,hne,hrs⟩ := closed_has_partner w₁ w₂ C hC t ht s hs
    rw [hC'] at hr
    have he := (Finset.mem_insert.mp hr).resolve_left hne
    exact Finset.mem_singleton.mp he ▸ hrs
  intro i
  by_cases hi : i=Fin.last d
  · subst i
    have h := hshare _ (pairTestSlots_inr_mem w₁ w₂ t)
    exact (pairTestSlots_inr_iff w₁ w₂ q _).mp h
  · obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    have h := hshare _ (pairTestSlots_inl_mem w₁ w₂ t j)
    exact (pairTestSlots_inl_iff w₁ w₂ q j _).mp h

/-- The two parts of a closed component have equal size, witnessed by identical
sets of last-axis positions and the separate injections. -/
theorem closed_bipartite_card (C : Finset (PairTest w₁ w₂)) (hC : ClosedPairComponent w₁ w₂ C) :
    (C.filter fun t => ∃ a,t=Sum.inl a).card = (C.filter fun t => ∃ c,t=Sum.inr c).card := by
  classical
  let L := C.filter fun t => ∃ a,t=Sum.inl a
  let R := C.filter fun t => ∃ c,t=Sum.inr c
  let pos := fun t : PairTest w₁ w₂ => pairTestPosition w₁ w₂ t (Fin.last d)
  have hL : Set.InjOn pos L := by
    intro t ht q hq h
    obtain ⟨a,rfl⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨c,rfl⟩ := (Finset.mem_filter.mp hq).2
    exact congrArg Sum.inl ((w₁.2 (Fin.last d)).injective h)
  have hR : Set.InjOn pos R := by
    intro t ht q hq h
    obtain ⟨a,rfl⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨c,rfl⟩ := (Finset.mem_filter.mp hq).2
    exact congrArg Sum.inr ((w₂.2 (Fin.last d)).injective h)
  have he : L.image pos = R.image pos := by
    ext j
    constructor
    · intro hj
      obtain ⟨t,ht,htj⟩ := Finset.mem_image.mp hj
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp ht).2
      subst t
      obtain ⟨q,hq,hne,hqs⟩ := closed_has_partner w₁ w₂ C hC _ (Finset.mem_filter.mp ht).1
        (.inr j) (htj ▸ pairTestSlots_inr_mem w₁ w₂ (.inl a))
      have hpos := (pairTestSlots_inr_iff w₁ w₂ q j).mp hqs
      cases q with
      | inl c =>
        have h := (w₁.2 (Fin.last d)).injective (hpos.symm.trans htj.symm)
        exact (hne (congrArg Sum.inl h)).elim
      | inr c =>
        exact Finset.mem_image.mpr ⟨.inr c,Finset.mem_filter.mpr ⟨hq,c,rfl⟩,hpos.symm⟩
    · intro hj
      obtain ⟨t,ht,htj⟩ := Finset.mem_image.mp hj
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp ht).2
      subst t
      obtain ⟨q,hq,hne,hqs⟩ := closed_has_partner w₁ w₂ C hC _ (Finset.mem_filter.mp ht).1
        (.inr j) (htj ▸ pairTestSlots_inr_mem w₁ w₂ (.inr a))
      have hpos := (pairTestSlots_inr_iff w₁ w₂ q j).mp hqs
      cases q with
      | inr c =>
        have h := (w₂.2 (Fin.last d)).injective (hpos.symm.trans htj.symm)
        exact (hne (congrArg Sum.inr h)).elim
      | inl c =>
        exact Finset.mem_image.mpr ⟨.inl c,Finset.mem_filter.mpr ⟨hq,c,rfl⟩,hpos.symm⟩
  change L.card=R.card
  rw [←Finset.card_image_of_injOn hL,←Finset.card_image_of_injOn hR,he]

theorem closed_card_even (C : Finset (PairTest w₁ w₂)) (hC : ClosedPairComponent w₁ w₂ C) :
    Even C.card := by
  classical
  have h := closed_bipartite_card w₁ w₂ C hC
  have he : (C.filter fun t => ∃ a,t=Sum.inl a).card +
      (C.filter fun t => ∃ c,t=Sum.inr c).card = C.card := by
    have hf : (C.filter fun t => ∃ c,t=Sum.inr c) =
        C.filter (fun t => ¬∃ a,t=Sum.inl a) := by ext t; cases t <;> simp
    rw [hf,Finset.card_filter_add_card_filter_not]
  exact ⟨(C.filter fun t => ∃ a,t=Sum.inl a).card,by omega⟩

/-- The extra loss N in the source is charged only to a closed component
with e≥2d_total; two-test components have already been counted as full pairs. -/
theorem closed_nonfull_edges_ge (C : Finset (PairTest w₁ w₂)) (hC : ClosedPairComponent w₁ w₂ C)
    (hnonempty : C.Nonempty) (hnofull : ∀ t∈C,∀ q∈C,t≠q→¬FullTestPair w₁ w₂ t q) :
    2*(d+1) ≤ (sharedSlots (pairTestSlots w₁ w₂) C).card := by
  classical
  have hpos := Finset.card_pos.mpr hnonempty
  obtain ⟨m,hm⟩ := closed_card_even w₁ w₂ C hC
  have hv : 4≤C.card := by
    by_contra! h
    have htwo : C.card=2 := by omega
    obtain ⟨t,q,hne,hC'⟩ := Finset.card_eq_two.mp htwo
    have ht : t∈C := by simp [hC']
    have hq : q∈C := by simp [hC']
    exact hnofull t ht q hq hne (closed_two_full w₁ w₂ C hC t q hne hC')
  have hcount := closed_card_mul (pairTestSlots w₁ w₂) C (d+1)
    (fun t _ => pairTestSlots_card w₁ w₂ t) (pairTest_degree_two w₁ w₂ C) hC
  have h := Nat.mul_le_mul_left (d+1) hv
  omega

end SharpSparseBases
