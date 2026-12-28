module

public import DoubleCritical.DisplayedServing
public import DoubleCritical.RequestConditions

/-! # Lemma 5.2, exact request-condition interface.
The label and obstruction types are subtypes of the finite lists already
constructed. No arbitrary empty requests or unproved extension property
are added. Each of the three conditions of §4 is supplied explicitly
from the deterministic phase structure and displayed optima. -/

@[expose] public section

namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation
universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (S : D.Separators H) (ρ : P) (X : Finset V)

noncomputable abbrev Labels := D.allowedLabels ρ X
noncomputable abbrev ObstructionIndices := D.allObstructions ρ X

noncomputable def indexedObstruction (i : D.ObstructionIndices ρ X) : Finset (D.Labels ρ X) := by
  classical
  exact Finset.univ.filter (fun l => l.val ∈ i.val)

def allowedSet (l : D.Labels ρ X) : Set V := l.val

omit [DecidableEq B] [Nonempty P] in
theorem allObstructions_allowed (i : D.ObstructionIndices ρ X) :
    i.val ⊆ D.allowedLabels ρ X := by
  classical
  have hi := i.property
  rcases Finset.mem_union.mp hi with ho | ht
  · obtain ⟨π,_,he⟩ := Finset.mem_image.mp ho
    rw [← he]
    exact D.otherObstruction_allowed ρ X π
  · obtain ⟨L,hL,he⟩ := Finset.mem_image.mp ht
    rw [← he]
    exact D.targetObstruction_allowed ρ X hL

omit [DecidableEq B] [Nonempty P] in
theorem lift_hits_transversal (T : Finset (Finset V))
    (h : ∀ A ∈ D.allObstructions ρ X, Hits T A) :
    Transversal (D.indexedObstruction ρ X) {l : D.Labels ρ X | l.val ∈ T} := by
  intro i
  obtain ⟨L,hT,hB⟩ := h i.val i.property
  refine ⟨⟨L,D.allObstructions_allowed ρ X i hB⟩,?_ ,hT⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB⟩

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include H in
/-- Any allowed set is proper since a root special set contains at least
two distinct vertices of the same block, whereas a label meets a block
at most once. -/
theorem allowed_proper (hp : 2≤p) (l : D.Labels ρ X) :
    (D.allowedSet ρ X l)ᶜ.Nonempty := by
  classical
  have hc : 2 ≤ (D.special ρ).card := by rw [H.specialCard]; exact hp
  have hlt : 1 < (D.special ρ).card := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hlt
  by_cases hxL : x ∈ l.val
  · refine ⟨y,?_⟩
    intro hyL
    exact hxy (D.label_meets_block_once ρ X l.property hxL hyL
      ((D.specialRoot ρ x hx).trans (D.specialRoot ρ y hy).symm))
  · exact ⟨x,hxL⟩

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include H in
/-- Every outside-singleton obstruction contains some label because every
phase has a bin containing witnesses, disjoint from its special set. -/
theorem outsideSingletons_nonempty (hs : s=9*p) (hp : 2≤p) (π : P) :
    (D.outsideSingletons π).Nonempty := by
  classical
  have hb : 0 < Fintype.card B := by rw [H.binCount,hs]; omega
  let _ : Nonempty B := Fintype.card_pos_iff.mp hb
  obtain ⟨b⟩ := ‹Nonempty B›
  have hq : 0 < (H.witness π b).card := by rw [H.witnessCard]; have hh := H.largeParameters.2; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hq
  have hv' := H.witnessSubset π b hv
  have hn : v ∉ D.special π := fun he => Finset.disjoint_left.mp (D.specialBinDisjoint π b) he hv'
  exact ⟨{v},Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩⟩

omit [DecidableEq B] [Nonempty P] in
include H in
theorem indexedObstruction_nonempty (hs : s=9*p) (hp : 2≤p) (i : D.ObstructionIndices ρ X) :
    (D.indexedObstruction ρ X i).Nonempty := by
  classical
  have h : i.val.Nonempty := by
    have hi := i.property
    rcases Finset.mem_union.mp hi with ho | ht
    · obtain ⟨π,_,he⟩ := Finset.mem_image.mp ho
      obtain ⟨v,hv⟩ := D.outsideSingletons_nonempty H hs hp π
      rw [← he]
      exact ⟨v,Finset.mem_union_left _ hv⟩
    · obtain ⟨L,_,he⟩ := Finset.mem_image.mp ht
      rw [← he]
      exact ⟨L,Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩
  obtain ⟨L,hL⟩ := h
  exact ⟨⟨L,D.allObstructions_allowed ρ X i hL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩⟩

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem singleton_recognition_max (π : P) {z : V} (hz : z ∈ D.special π) :
    D.recognitionCount ({z}:Finset V)=(({z}:Finset V) ∩ D.special π).card := by
  classical
  have hr : D.recognitionCount ({z}:Finset V)≤1 := by
    unfold recognitionCount
    apply Finset.sup_le
    intro θ _
    exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
  have hl := D.recognitionCount_ge ({z}:Finset V) π
  have hcard : (({z}:Finset V) ∩ D.special π).card=1 := by
    have he : ({z}:Finset V) ∩ D.special π = {z} := by
      apply Finset.inter_eq_left.mpr
      intro x hx
      simpa [Finset.mem_singleton.mp hx] using hz
    rw [he,Finset.card_singleton]
  omega

include H S in
/-- The exact finite RequestConditions conclusion of manuscript Lemma 5.2.
The mathematical realizability of H/S remains the previous construction
obligation; these are not asserted as final theorem hypotheses. -/
theorem lemma52_requestConditions (hs : s=9*p) (hp : 2≤p) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special ρ).card)
    (hdef : chi (D.graph.induce (X : Set V)) > D.recognitionCount X) :
    RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) := by
  classical
  constructor
  · exact D.allowed_proper H ρ X hp
  · exact D.indexedObstruction_nonempty H ρ X hs hp
  · intro C
    let C' : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin (chi D.graph)) :=
      SimpleGraph.Coloring.mk (fun x => C x.val) (fun h he => C.valid h he)
    have hchi := D.chi_exact H hs
    obtain ⟨π,hm,hsp,hrep,_⟩ := D.optimal_phase_no_spare H C' hs hchi
    have hex : ∃ A ∈ D.allObstructions ρ X, ∀ L∈A, ¬D.ServesLabel C' L := by
      by_cases hne : π=ρ
      · subst π
        obtain ⟨L,hL,hfail⟩ := D.target_phase_some_request_fails H C' ρ X hm hsp hrep (by simpa [hmax] using hdef)
        refine ⟨D.targetObstruction ρ L,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨L,hL,rfl⟩),?_⟩
        intro M hM
        rcases Finset.mem_union.mp hM with ho | hi
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ho
          exact D.outside_singleton_unserved H C' ρ hm hsp hrep (Finset.mem_sdiff.mp hz).2
        · simpa [Finset.mem_singleton.mp hi] using hfail
      · refine ⟨D.otherObstruction ρ X π,Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨π,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,rfl⟩),?_⟩
        exact fun _ hL => D.other_obstruction_unserved H C' ρ π X hne hm hsp hrep hL
    obtain ⟨A,hA,hfail⟩ := hex
    refine ⟨⟨A,hA⟩,?_⟩
    intro l hl hserved
    apply hfail l.val (Finset.mem_filter.mp hl).2
    obtain ⟨v,hv⟩ := hserved
    refine ⟨C v,⟨v,(D.class_emptyDeletion_iff C' v (C v)).mpr rfl⟩,?_⟩
    intro w hw
    exact hv w ((D.class_emptyDeletion_iff C' w (C v)).mp hw)
  · refine ⟨D.displayedOptimum H hs ρ X hX hmax,
      {l : D.Labels ρ X | l.val ∈ D.targetTransversal ρ X},
      D.lift_hits_transversal ρ X _ (D.targetTransversal_hits H S ρ X hX),?_⟩
    intro l hl
    exact D.served_by_displayed_optimum H hs ρ X hX hmax (D.allowedSet ρ X l)
      (D.displayed_target_labels_served H ρ X hX hl)
  · intro l z hz
    obtain ⟨π,_,hzπ,_,hhit⟩ := D.incidenceTransversal_hits H S ρ X l.property z hz
    let Y : Finset V := {z}
    have hY : Y.card≤h := by simpa [Y] using S.hpos
    have hπ := D.singleton_recognition_max π hzπ
    have hYset : (Y : Set V) = {z} := by simp [Y]
    refine ⟨{a : D.Labels ρ X | a.val ∈ D.incidenceTransversal l.val z π},
      Finset.mem_insert_self _ _,D.lift_hits_transversal ρ X _ hhit,?_⟩
    rw [← hYset]
    refine ⟨D.displayedOptimum H hs π Y hY hπ,?_⟩
    intro a ha hne
    rcases Finset.mem_insert.mp ha with he | hm
    · exact (hne (Subtype.ext he)).elim
    · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
      have hserve := D.displayed_special_singleton_served π Y hw
      exact D.served_by_displayed_optimum H hs π Y hY hπ (D.allowedSet ρ X a) (by simpa [allowedSet,← he] using hserve)

omit [DecidableEq B] [Nonempty P] in
include H in
theorem lemma52_cardinal_bounds (hX : X.card≤h) :
    Fintype.card (D.Labels ρ X) ≤ Fintype.card V+h ∧
      Fintype.card (D.ObstructionIndices ρ X) ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  constructor
  · simpa using D.allowedLabels_count_le ρ X hX
  · simpa using D.obstruction_count_le H ρ X hX

end DoubleCritical.PhaseData
