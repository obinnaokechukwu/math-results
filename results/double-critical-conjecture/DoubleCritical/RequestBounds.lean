module

public import DoubleCritical.RequestLabels

/-! # Finite cardinal bounds in Lemma 5.2.
Relevant bins meet the ordinary target and are mutually disjoint, so they
inject into that target. For a fixed ordinary target vertex, every phase
contributes at most one nonneighbor in the root special block, plus at
most h marked exceptions. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable (ρ : P) (X : Finset V)

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem relevantBins_card_le_target :
    (D.relevantBins ρ X).card ≤ (D.ordinaryTarget ρ X).card := by
  classical
  let f : ↥(D.relevantBins ρ X : Finset B) → ↥(D.ordinaryTarget ρ X : Finset V) := fun b =>
    ⟨Classical.choose (Finset.mem_filter.mp b.property).2,
      (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp b.property).2)).2⟩
  have hinj : Function.Injective f := by
    intro b c he
    apply Subtype.ext
    by_contra hne
    have h1 := (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp b.property).2)).1
    have h2 := (Finset.mem_inter.mp (Classical.choose_spec (Finset.mem_filter.mp c.property).2)).1
    have hh := congrArg (fun x : ↥(D.ordinaryTarget ρ X : Finset V) => x.val) he
    change (f b).val ∈ D.bin ρ b.val at h1
    change (f c).val ∈ D.bin ρ c.val at h2
    rw [←hh] at h2
    exact Finset.disjoint_left.mp (D.binsDisjoint ρ b.val c.val hne) h1 h2
  simpa using Fintype.card_le_of_injective f hinj

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem remainder_count_le (hX : X.card ≤ h) :
    (D.remainders ρ X).card ≤ h :=
  Finset.card_image_le.trans ((D.relevantBins_card_le_target ρ X).trans
    ((Finset.card_le_card (Finset.sdiff_subset (s:=X) (t:=D.special ρ))).trans hX))

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem allowedLabels_count_le (hX : X.card ≤ h) :
    (D.allowedLabels ρ X).card ≤ Fintype.card V+h := by
  have hs : D.singletonLabels.card ≤ Fintype.card V := by
    exact Finset.card_image_le.trans (by simp)
  have hu := Finset.card_union_le D.singletonLabels (D.remainders ρ X)
  have hr := D.remainder_count_le ρ X hX
  change (D.singletonLabels ∪ D.remainders ρ X).card ≤ _
  omega

noncomputable def sharedSpecialsInPhase (θ : P) (y : V) : Finset V := by
  classical
  exact (D.special ρ).filter (fun v => ∃ b, v ∈ D.bin θ b ∧ y ∈ D.bin θ b)

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem sharedSpecialsInPhase_card_le_one (θ : P) (y : V) :
    (D.sharedSpecialsInPhase ρ θ y).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro v hv w hw
  have hvs := (Finset.mem_filter.mp hv).1
  have hws := (Finset.mem_filter.mp hw).1
  obtain ⟨b,hvb,hyb⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨c,hwc,hyc⟩ := (Finset.mem_filter.mp hw).2
  have he : b=c := by
    by_contra hn
    exact Finset.disjoint_left.mp (D.binsDisjoint θ b c hn) hyb hyc
  subst c
  exact D.binAtMostOnePerBlock θ b v w hvb hwc
    ((D.specialRoot ρ v hvs).trans (D.specialRoot ρ w hws).symm)

noncomputable def badForVertex (y : V) : Finset V := by
  classical
  exact (D.special ρ \ X).filter (fun v => ¬D.graph.Adj v y)

omit [Fintype V] [DecidableEq P] [DecidableEq B] in
theorem badForVertex_subset {y : V} (hy : y ∈ D.ordinaryTarget ρ X) :
    D.badForVertex ρ X y ⊆ D.marks ∪
      (Finset.univ : Finset P).biUnion (fun θ => D.sharedSpecialsInPhase ρ θ y) := by
  classical
  intro v hv
  have hvs : v ∈ D.special ρ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  have hna : ¬D.graph.Adj v y := (Finset.mem_filter.mp hv).2
  have hne : v ≠ y := fun e => (Finset.mem_sdiff.mp hy).2 (e ▸ hvs)
  by_cases hm : v ∈ D.marks
  · exact Finset.mem_union_left _ hm
  · have he := D.adj_unmarked_pair_iff (x:=v) (y:=y) (fun h' => hm h'.1)
    have hh : ∃ θ b, v ∈ D.bin θ b ∧ y ∈ D.bin θ b := by
      by_contra hn
      exact hna (he.mpr ⟨hne,fun θ b hx => hn ⟨θ,b,hx⟩⟩)
    obtain ⟨θ,b,hvb,hyb⟩ := hh
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨θ,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hvs,⟨b,hvb,hyb⟩⟩⟩)

omit [DecidableEq B] in
include H in
theorem badForVertex_card_le {y : V} (hy : y ∈ D.ordinaryTarget ρ X) :
    (D.badForVertex ρ X y).card ≤ Fintype.card P+h := by
  classical
  have hu : ((Finset.univ : Finset P).biUnion fun θ => D.sharedSpecialsInPhase ρ θ y).card ≤ Fintype.card P := by
    simpa using (Finset.card_biUnion_le_card_mul (Finset.univ : Finset P)
      (fun θ => D.sharedSpecialsInPhase ρ θ y) 1 (fun θ _ => D.sharedSpecialsInPhase_card_le_one ρ θ y))
  have hs := Finset.card_le_card (D.badForVertex_subset ρ X hy)
  have hc := Finset.card_union_le D.marks ((Finset.univ : Finset P).biUnion fun θ => D.sharedSpecialsInPhase ρ θ y)
  have hm := H.markedCard
  omega

omit [DecidableEq B] in
include H in
theorem badSpecials_card_le (hX : X.card ≤ h) :
    (D.badSpecials ρ X).card ≤ h*(Fintype.card P+h) := by
  classical
  have hsub : D.badSpecials ρ X ⊆ (D.ordinaryTarget ρ X).biUnion (D.badForVertex ρ X) := by
    intro v hv
    obtain ⟨y,hy,hna⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,hna⟩⟩
  have hY : (D.ordinaryTarget ρ X).card ≤ h := (Finset.card_le_card Finset.sdiff_subset).trans hX
  calc
    _ ≤ ((D.ordinaryTarget ρ X).biUnion (D.badForVertex ρ X)).card := Finset.card_le_card hsub
    _ ≤ (D.ordinaryTarget ρ X).card*(Fintype.card P+h) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun y hy => D.badForVertex_card_le H ρ X hy)
    _ ≤ _ := Nat.mul_le_mul_right _ hY

omit [DecidableEq B] in
include H in
theorem targetRequests_count_le (hX : X.card ≤ h) :
    (D.targetRequests ρ X).card ≤ h+h*(Fintype.card P+h) := by
  have hr := D.remainder_count_le ρ X hX
  have hb := D.badSpecials_card_le H ρ X hX
  have hi : ((D.badSpecials ρ X).image (fun v => ({v}:Finset V))).card ≤
      (D.badSpecials ρ X).card := Finset.card_image_le
  have hu := Finset.card_union_le (D.remainders ρ X) ((D.badSpecials ρ X).image (fun v => ({v}:Finset V)))
  change (D.remainders ρ X ∪ (D.badSpecials ρ X).image (fun v => ({v}:Finset V))).card ≤ _
  omega

noncomputable def allObstructions : Finset (Finset (Finset V)) :=
  ((Finset.univ.erase ρ).image (D.otherObstruction ρ X)) ∪
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))

omit [DecidableEq B] in
include H in
theorem obstruction_count_le (hX : X.card ≤ h) :
    (D.allObstructions ρ X).card ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  have ho : ((Finset.univ.erase ρ).image (D.otherObstruction ρ X)).card ≤ Fintype.card P :=
    Finset.card_image_le.trans (by simp)
  have ht : ((D.targetRequests ρ X).image (D.targetObstruction ρ)).card ≤ h+h*(Fintype.card P+h) :=
    Finset.card_image_le.trans (D.targetRequests_count_le H ρ X hX)
  have hu := Finset.card_union_le ((Finset.univ.erase ρ).image (D.otherObstruction ρ X))
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))
  change (((Finset.univ.erase ρ).image (D.otherObstruction ρ X)) ∪
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))).card ≤ _
  rw [Nat.mul_add,Nat.mul_one]
  omega

end DoubleCritical.PhaseData
