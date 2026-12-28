module

public import DoubleCritical.TargetObstruction
public import DoubleCritical.Extension

/-! # Displayed deletion colorings serve the target and incidence labels.
The exact palette consists of surviving special singleton colors and every
bin name. If the selected phase maximizes the special intersection, its
palette has the proven chromatic number, so recolor by a finite equivalence
to use the canonical optimum colors. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_special_singleton_served (π : P) (X : Finset V)
    {z : V} (hz : z ∈ D.special π \ X) :
    ServedAfterDeletion (D.displayedDeletionColoring π X) ({z} : Set V) := by
  classical
  let v : ((X : Set V)ᶜ : Set V) := ⟨z,(Finset.mem_sdiff.mp hz).2⟩
  refine ⟨v,?_⟩
  intro w he
  have hv : D.displayedDeletionColoring π X v = Sum.inl (⟨z,hz⟩ : ↥(D.special π \ X : Finset V)) := by
    change (if h : z ∈ D.special π then
      Sum.inl (⟨z,Finset.mem_sdiff.mpr ⟨h,v.property⟩⟩ : ↥(D.special π \ X : Finset V))
      else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = _
    rw [dite_eq_left (Finset.mem_sdiff.mp hz).1]
  rw [hv] at he
  change (if h : w.val ∈ D.special π then
    Sum.inl (⟨w.val,Finset.mem_sdiff.mpr ⟨h,w.property⟩⟩ : ↥(D.special π \ X : Finset V))
    else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = _ at he
  by_cases hw : w.val ∈ D.special π
  · rw [dite_eq_left hw] at he
    have he' : (⟨w.val,Finset.mem_sdiff.mpr ⟨hw,w.property⟩⟩ : ↥(D.special π \ X : Finset V)) = ⟨z,hz⟩ :=
      Sum.inl.inj he
    exact Set.mem_singleton_iff.mpr (congrArg (fun z : ↥(D.special π \ X : Finset V) => z.val) he')
  · rw [dite_eq_right hw] at he
    exact (Sum.inr_ne_inl he).elim

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_bin_color (π : P) (X : Finset V)
    (b : B) (v : ((X : Set V)ᶜ : Set V)) (hv : v.val ∈ D.bin π b) :
    D.displayedDeletionColoring π X v = Sum.inr b := by
  classical
  have hvs : v.val ∉ D.special π := fun he => Finset.disjoint_left.mp (D.specialBinDisjoint π b) he hv
  have hu := D.unique_bin_of_ordinary π hvs
  have hchosen := Classical.choose_spec (ExistsUnique.exists hu)
  have he : Classical.choose (ExistsUnique.exists hu)=b := hu.unique hchosen hv
  change (if h : v.val ∈ D.special π then
    Sum.inl (⟨v.val,Finset.mem_sdiff.mpr ⟨h,v.property⟩⟩ : ↥(D.special π \ X : Finset V))
    else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = Sum.inr b
  rw [dite_eq_right hvs,he]

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_color_in_bin (π : P) (X : Finset V)
    (b : B) (v : ((X : Set V)ᶜ : Set V))
    (hcol : D.displayedDeletionColoring π X v=Sum.inr b) :
    v.val ∈ D.bin π b := by
  classical
  change (if h : v.val ∈ D.special π then
    Sum.inl (⟨v.val,Finset.mem_sdiff.mpr ⟨h,v.property⟩⟩ : ↥(D.special π \ X : Finset V))
    else Sum.inr (Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π h)))) = Sum.inr b at hcol
  by_cases hvs : v.val ∈ D.special π
  · rw [dite_eq_left hvs] at hcol
    exact (Sum.inl_ne_inr hcol).elim
  · rw [dite_eq_right hvs] at hcol
    have he : Classical.choose (ExistsUnique.exists (D.unique_bin_of_ordinary π hvs))=b :=
      Sum.inr.inj hcol
    have hchosen := Classical.choose_spec (ExistsUnique.exists (D.unique_bin_of_ordinary π hvs))
    exact he ▸ hchosen

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem displayed_bin_remainder_served (π : P) (X : Finset V)
    (b : B) (hne : (D.bin π b \ X).Nonempty) :
    ServedAfterDeletion (D.displayedDeletionColoring π X) ((D.bin π b \ X : Finset V) : Set V) := by
  obtain ⟨z,hz⟩ := hne
  let v : ((X : Set V)ᶜ : Set V) := ⟨z,(Finset.mem_sdiff.mp hz).2⟩
  refine ⟨v,?_⟩
  intro w he
  have hv := D.displayed_bin_color π X b v (Finset.mem_sdiff.mp hz).1
  exact Finset.mem_sdiff.mpr ⟨D.displayed_color_in_bin π X b w (he.trans hv),w.property⟩

omit [Fintype P] [DecidableEq B] in
include H in
theorem displayed_target_labels_served (ρ : P) (X : Finset V) (hX : X.card≤h)
    {L : Finset V} (hL : L ∈ D.targetTransversal ρ X) :
    ServedAfterDeletion (D.displayedDeletionColoring ρ X) (L : Set V) := by
  classical
  rcases Finset.mem_union.mp hL with hrem | hspecial
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hrem
    have hc := D.remainder_card_ge H ρ X hX (L:=D.bin ρ b \ X) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    have hq := H.largeParameters.2
    exact D.displayed_bin_remainder_served ρ X b (Finset.card_pos.mp (by omega))
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hspecial
    simpa only [Finset.coe_singleton] using D.displayed_special_singleton_served ρ X hz

include H in
/-- The chromatic number is exact for the displayed palette when the chosen
phase maximizes the intersection. -/
theorem displayed_optimal_card [Nonempty P] (hs : s=9*p)
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special π).card) :
    Fintype.card (↥(D.special π \ X : Finset V) ⊕ B) = chi (deleteVertices D.graph (X : Set V)) := by
  rw [Fintype.card_sum,Fintype.card_coe,H.binCount,D.displayedDeletionCard H π X,
    D.deletion_chi_exact H hs X hX,hmax]
  have hr := D.recognitionCount_le H X
  rw [hmax] at hr
  omega

include H in
noncomputable def displayedOptimum [Nonempty P] (hs : s=9*p)
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special π).card) :
    (deleteVertices D.graph (X : Set V)).Coloring (Fin (chi (deleteVertices D.graph (X : Set V)))) :=
  (deleteVertices D.graph (X : Set V)).recolorOfEquiv
    (Fintype.equivFinOfCardEq (D.displayed_optimal_card H hs π X hX hmax)) (D.displayedDeletionColoring π X)

theorem served_by_displayed_optimum [Nonempty P] (hs : s=9*p)
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X ∩ D.special π).card)
    (L : Set V) (hL : ServedAfterDeletion (D.displayedDeletionColoring π X) L) :
    ServedAfterDeletion (D.displayedOptimum H hs π X hX hmax) L := by
  obtain ⟨v,hv⟩ := hL
  refine ⟨v,?_⟩
  intro w he
  let e := Fintype.equivFinOfCardEq (D.displayed_optimal_card H hs π X hX hmax)
  unfold displayedOptimum at he
  change e (D.displayedDeletionColoring π X w) = e (D.displayedDeletionColoring π X v) at he
  exact hv w (e.injective he)

end DoubleCritical.PhaseData
