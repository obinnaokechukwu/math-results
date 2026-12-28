module

public import DoubleCritical.TypeWitnesses

/-! # Lemma 5.2 request labels and obstruction sets.
Labels are the actual allowed sets, not new unrelated names. Remainders
are precisely the relevant bins after deleting X. The other-phase obstruction
uses the essential disjointness test against that phase's special set. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (ρ : P) (X : Finset V)

def ordinaryTarget : Finset V := X \ D.special ρ

noncomputable def relevantBins : Finset B := by
  classical
  exact Finset.univ.filter (fun b => ((D.bin ρ b) ∩ D.ordinaryTarget ρ X).Nonempty)

noncomputable def remainders : Finset (Finset V) := by
  classical
  exact (D.relevantBins ρ X).image (fun b => D.bin ρ b \ X)

def singletonLabels (_D : PhaseData V P B K) : Finset (Finset V) :=
  Finset.univ.image (fun x : V => ({x} : Finset V))

noncomputable def allowedLabels : Finset (Finset V) :=
  D.singletonLabels ∪ D.remainders ρ X

noncomputable def badSpecials : Finset V := by
  classical
  exact (D.special ρ \ X).filter
    (fun v => ∃ y ∈ D.ordinaryTarget ρ X, ¬D.graph.Adj v y)

noncomputable def targetRequests : Finset (Finset V) :=
  D.remainders ρ X ∪ (D.badSpecials ρ X).image (fun v => ({v} : Finset V))

def outsideSingletons (π : P) : Finset (Finset V) :=
  (Finset.univ \ D.special π).image (fun v => ({v} : Finset V))

noncomputable def otherObstruction (π : P) : Finset (Finset V) := by
  classical
  exact D.outsideSingletons π ∪ (D.remainders ρ X).filter (fun L => Disjoint L (D.special π))

def targetObstruction (L : Finset V) : Finset (Finset V) :=
  D.outsideSingletons ρ ∪ {L}

def singletonsOf (_D : PhaseData V P B K) (S : Finset V) : Finset (Finset V) := S.image (fun x => ({x} : Finset V))

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem remainder_in_label {b : B} (hb : b ∈ D.relevantBins ρ X) :
    D.bin ρ b \ X ∈ D.allowedLabels ρ X :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem label_meets_block_once {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (hblock : D.block x=D.block y) : x=y := by
  classical
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    exact D.binAtMostOnePerBlock ρ b x y (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hblock

omit [Fintype P] [DecidableEq B] in
include H in
/-- Every remainder retains at least q-h vertices, as the entire original
bin contains its q witnesses. -/
theorem remainder_card_ge (hX : X.card ≤ h) {L : Finset V} (hL : L ∈ D.remainders ρ X) :
    q-h ≤ L.card := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hL
  have hq : q ≤ (D.bin ρ b).card :=
    (H.witnessCard ρ b).symm.le.trans (Finset.card_le_card (H.witnessSubset ρ b))
  have hc := Finset.card_le_card_sdiff_add_card (s:=D.bin ρ b) (t:=X)
  omega

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
/-- All displayed target requests are allowed. No label is introduced in an
obstruction that was not already an allowed request. -/
theorem targetRequests_allowed :
    D.targetRequests ρ X ⊆ D.allowedLabels ρ X := by
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact Finset.mem_union_right _ h
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem outsideSingletons_allowed (π : P) :
    D.outsideSingletons π ⊆ D.allowedLabels ρ X := by
  intro L hL
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hL
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem otherObstruction_allowed (π : P) :
    D.otherObstruction ρ X π ⊆ D.allowedLabels ρ X := by
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact D.outsideSingletons_allowed ρ X π h
  · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem targetObstruction_allowed {L : Finset V} (hL : L ∈ D.targetRequests ρ X) :
    D.targetObstruction ρ L ⊆ D.allowedLabels ρ X := by
  intro M hm
  rcases Finset.mem_union.mp hm with h | h
  · exact D.outsideSingletons_allowed ρ X ρ h
  · rw [Finset.mem_singleton.mp h]
    exact D.targetRequests_allowed ρ X hL

omit [Fintype P] [DecidableEq B] in
include H in
/-- Exact separation hypothesis (6) guarantees a surviving special vertex
of ρ outside any other phase's special set. -/
theorem exists_surviving_outside (hX : X.card ≤ h) (π : P)
    (hsep : ((D.special π) ∩ (D.special ρ)).card < p-h) :
    ∃ v ∈ D.special ρ \ X, v ∉ D.special π := by
  classical
  have hsurv : p-h ≤ (D.special ρ \ X).card := by
    have hc := Finset.card_le_card_sdiff_add_card (s:=D.special ρ) (t:=X)
    rw [H.specialCard] at hc
    omega
  by_contra hn
  have hsub : D.special ρ \ X ⊆ D.special π ∩ D.special ρ := by
    intro v hv
    have hmem : v ∈ D.special π := by
      by_contra hno
      exact hn ⟨v,hv,hno⟩
    exact Finset.mem_inter.mpr ⟨hmem,(Finset.mem_sdiff.mp hv).1⟩
  exact (Nat.not_lt_of_ge (hsurv.trans (Finset.card_le_card hsub))) hsep

omit [Fintype P] [DecidableEq B] in
include H in
/-- The other-phase obstruction is hit by a surviving special singleton in
the displayed target phase. -/
theorem target_hits_other_obstruction (hX : X.card ≤ h) (π : P)
    (hsep : ((D.special π) ∩ (D.special ρ)).card < p-h) :
    ∃ L, L ∈ D.singletonsOf (D.special ρ \ X) ∧ L ∈ D.otherObstruction ρ X π := by
  obtain ⟨v,hv,hno⟩ := D.exists_surviving_outside H ρ X hX π hsep
  refine ⟨{v}, Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hno⟩,rfl⟩)

end DoubleCritical.PhaseData
