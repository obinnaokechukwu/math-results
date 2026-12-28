module

public import DoubleCritical.SpecialForms
public import Mathlib.Data.Fintype.EquivFin

/-! # Explicit reservations for the marked block (§5.1).
Use distinct forms for the two triples of each mark and for each maximal
face. The latter uses only one level of its reserved form. This is a
permitted choice of the manuscript's distinct level reservations; the
other levels have empty trace. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {E : Type w} [Fintype E] [DecidableEq E]
variable {d : ℕ}

abbrev Level (d : ℕ) (E : Type w) := Form d × E
abbrev Reservations (M : Finset V) (K : Type v) (d : ℕ) :=
  ((M × Fin 2) ⊕ K) ↪ Form d

omit [Fintype V] [DecidableEq V] [DecidableEq K] [Fintype E] [DecidableEq E] in
theorem reservation_exists (M : Finset V)
    (hroom : 2*M.card+Fintype.card K≤2*d+1) :
    Nonempty (Reservations M K d) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,form_count]
  omega

variable {M : Finset V} (r : Reservations M K d) (face : K → Finset V) (a₀ : E)

/-- All levels belonging to either reserved form of a mark prescribe its
singleton; a reserved maximal face prescribes that face at value a₀. -/
noncomputable def reservationTrace (L : Level d E) : Finset V := by
  classical
  exact Finset.univ.filter (fun z =>
    (∃ (x : M) (i : Fin 2), x.val=z ∧ r (Sum.inl (x,i))=L.1) ∨
    (∃ k : K, r (Sum.inr k)=L.1 ∧ L.2=a₀ ∧ z∈face k))

omit [DecidableEq K] [Fintype E] in
theorem mem_reservationTrace (L : Level d E) (z : V) :
    z∈reservationTrace r face a₀ L ↔
      (∃ (x : M) (i : Fin 2), x.val=z ∧ r (Sum.inl (x,i))=L.1) ∨
      (∃ k : K, r (Sum.inr k)=L.1 ∧ L.2=a₀ ∧ z∈face k) := by
  classical
  simp [reservationTrace]

omit [DecidableEq K] [Fintype E] in
theorem reservation_mark (x : M) (i : Fin 2) (a : E) :
    reservationTrace r face a₀ (r (Sum.inl (x,i)),a)={x.val} := by
  ext z
  rw [mem_reservationTrace,Finset.mem_singleton]
  constructor
  · rintro (⟨y,j,hy,he⟩ | ⟨k,he,_,_⟩)
    · have h := Sum.inl.inj (r.injective he)
      exact hy.symm.trans (congrArg (fun t : M × Fin 2 => t.1.val) h)
    · cases r.injective he
  · intro hz
    exact Or.inl ⟨x,i,hz.symm,rfl⟩

omit [DecidableEq K] [Fintype E] in
theorem reservation_face (k : K) :
    reservationTrace r face a₀ (r (Sum.inr k),a₀)=face k := by
  ext z
  rw [mem_reservationTrace]
  constructor
  · rintro (⟨x,i,_,he⟩ | ⟨j,he,_,hz⟩)
    · cases r.injective he
    · have hj := Sum.inr.inj (r.injective he)
      exact hj ▸ hz
  · intro hz; exact Or.inr ⟨k,rfl,rfl,hz⟩

omit [DecidableEq K] [Fintype E] in
theorem reservation_trace_subset (hface : ∀ k,face k⊆M) (L : Level d E) :
    reservationTrace r face a₀ L⊆M := by
  intro z hz
  rcases (mem_reservationTrace r face a₀ L z).mp hz with ⟨x,i,he,_⟩ | ⟨k,_,_,hk⟩
  · exact he ▸ x.property
  · exact hface k hk

omit [DecidableEq K] [Fintype E] in
theorem reservation_trace_classification (L : Level d E) :
    reservationTrace r face a₀ L=∅ ∨
      (∃ x : M,reservationTrace r face a₀ L={x.val}) ∨
      ∃ k : K,reservationTrace r face a₀ L=face k := by
  classical
  by_cases h : ∃ (x : M) (i : Fin 2),r (Sum.inl (x,i))=L.1
  · obtain ⟨x,i,he⟩ := h
    right; left
    have hL : (r (Sum.inl (x,i)),L.2)=L := Prod.ext he rfl
    exact ⟨x,hL ▸ reservation_mark r face a₀ x i L.2⟩
  · by_cases hk : ∃ k : K,r (Sum.inr k)=L.1 ∧ L.2=a₀
    · obtain ⟨k,he,ha⟩ := hk
      right; right
      have hL : (r (Sum.inr k),a₀)=L := Prod.ext he ha.symm
      exact ⟨k,hL ▸ reservation_face r face a₀ k⟩
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      rcases (mem_reservationTrace r face a₀ L z).mp hz with ⟨x,i,_,he⟩ | ⟨k,he,ha,_⟩
      · exact h ⟨x,i,he⟩
      · exact hk ⟨k,he,ha⟩

noncomputable def markLevels (x : M) : Finset (Level d E) := by
  classical
  exact Finset.univ.image (fun z : Fin 2 × E => (r (Sum.inl (x,z.1)),z.2))

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
theorem markLevels_card (x : M) :
    (markLevels (E:=E) r x).card=2*Fintype.card E := by
  classical
  unfold markLevels
  rw [Finset.card_image_of_injective _ (fun z t he => by
    apply Prod.ext
    · exact congrArg Prod.snd (Sum.inl.inj (r.injective (congrArg Prod.fst he)))
    · exact congrArg (fun p : Level d E => p.2) he),Finset.card_univ,Fintype.card_prod,Fintype.card_fin]

omit [DecidableEq K] in
theorem markLevels_trace (x : M) {L : Level d E} (hL : L∈markLevels (E:=E) r x) :
    reservationTrace r face a₀ L={x.val} := by
  obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hL
  exact reservation_mark r face a₀ x i a

omit [DecidableEq K] in
theorem mark_trace_count (x : M) :
    (Finset.univ.filter (fun L : Level d E => x.val∈reservationTrace r face a₀ L)).card
      ≤2*Fintype.card E+Fintype.card K := by
  classical
  let U := markLevels (E:=E) r x
  let W : Finset (Level d E) := Finset.univ.image (fun k : K => (r (Sum.inr k),a₀))
  have hs : Finset.univ.filter (fun L : Level d E => x.val∈reservationTrace r face a₀ L) ⊆ U∪W := by
    intro L hL
    rcases (mem_reservationTrace r face a₀ L x.val).mp (Finset.mem_filter.mp hL).2 with ⟨y,i,hy,he⟩ | ⟨k,he,ha,_⟩
    · have hxy : y=x := Subtype.ext hy
      subst y
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,L.2),Finset.mem_univ _,Prod.ext he rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Prod.ext he ha.symm⟩)
  have hu : U.card=2*Fintype.card E := markLevels_card r x
  have hw : W.card≤Fintype.card K := by
    simpa only [W,Finset.card_univ] using (Finset.card_image_le (s:=Finset.univ) (f:=fun k : K => (r (Sum.inr k),a₀)))
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le U W).trans (by omega))

end DoubleCritical.SpecialForms
