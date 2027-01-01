module

public import DoubleCriticalV2.Realization.PublicRequestFacts
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {β : K→Bool} {p s q h : ℕ}
variable (F : D.PublicRequestFacts β p s q h)
variable (ρ : P) (X : Finset V)

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_remainder_card_ge (hX : X.card ≤ h) {L : Finset V} (hL : L ∈ D.remainders ρ X) :
    q-h ≤ L.card := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hL
  have hq : q ≤ (D.bin ρ b).card :=
    F.binLower ρ b
  have hc := Finset.card_le_card_sdiff_add_card (s:=D.bin ρ b) (t:=X)
  omega

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_exists_surviving_outside (hX : X.card ≤ h) (π : P)
    (hsep : ((D.special π) ∩ (D.special ρ)).card < p-h) :
    ∃ v ∈ D.special ρ \ X, v ∉ D.special π := by
  classical
  have hsurv : p-h ≤ (D.special ρ \ X).card := by
    have hc := Finset.card_le_card_sdiff_add_card (s:=D.special ρ) (t:=X)
    rw [F.specialCard] at hc
    omega
  by_contra hn
  have hsub : D.special ρ \ X ⊆ D.special π ∩ D.special ρ := by
    intro v hv
    have hmem : v ∈ D.special π := by
      by_contra hno
      exact hn ⟨v,hv,hno⟩
    exact Finset.mem_inter.mpr ⟨hmem,(Finset.mem_sdiff.mp hv).1⟩
  exact (Nat.not_lt_of_ge (hsurv.trans (Finset.card_le_card hsub))) hsep

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_target_hits_other_obstruction (hX : X.card ≤ h) (π : P)
    (hsep : ((D.special π) ∩ (D.special ρ)).card < p-h) :
    ∃ L, L ∈ D.singletonsOf (D.special ρ \ X) ∧ L ∈ D.otherObstruction ρ X π := by
  obtain ⟨v,hv,hno⟩ := D.public_exists_surviving_outside F ρ X hX π hsep
  refine ⟨{v}, Finset.mem_image.mpr ⟨v,hv,rfl⟩,?_⟩
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hno⟩,rfl⟩)

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_badForVertex_card_le {y : V} (hy : y ∈ D.ordinaryTarget ρ X) :
    (D.badForVertex ρ X y).card ≤ Fintype.card P+h := by
  classical
  have hu : ((Finset.univ : Finset P).biUnion fun θ => D.sharedSpecialsInPhase ρ θ y).card ≤ Fintype.card P := by
    simpa using (Finset.card_biUnion_le_card_mul (Finset.univ : Finset P)
      (fun θ => D.sharedSpecialsInPhase ρ θ y) 1 (fun θ _ => D.sharedSpecialsInPhase_card_le_one ρ θ y))
  have hs := Finset.card_le_card (D.badForVertex_subset ρ X hy)
  have hc := Finset.card_union_le D.marks ((Finset.univ : Finset P).biUnion fun θ => D.sharedSpecialsInPhase ρ θ y)
  have hm := F.markedCard
  omega

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_badSpecials_card_le (hX : X.card ≤ h) :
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
      Finset.card_biUnion_le_card_mul _ _ _ (fun y hy => D.public_badForVertex_card_le F ρ X hy)
    _ ≤ _ := Nat.mul_le_mul_right _ hY

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_targetRequests_count_le (hX : X.card ≤ h) :
    (D.targetRequests ρ X).card ≤ h+h*(Fintype.card P+h) := by
  have hr := D.remainder_count_le ρ X hX
  have hb := D.public_badSpecials_card_le F ρ X hX
  have hi : ((D.badSpecials ρ X).image (fun v => ({v}:Finset V))).card ≤
      (D.badSpecials ρ X).card := Finset.card_image_le
  have hu := Finset.card_union_le (D.remainders ρ X) ((D.badSpecials ρ X).image (fun v => ({v}:Finset V)))
  change (D.remainders ρ X ∪ (D.badSpecials ρ X).image (fun v => ({v}:Finset V))).card ≤ _
  omega

include F in
omit [DecidableEq B] in
theorem public_obstruction_count_le (hX : X.card ≤ h) :
    (D.allObstructions ρ X).card ≤ Fintype.card P+h*(Fintype.card P+h+1) := by
  have ho : ((Finset.univ.erase ρ).image (D.otherObstruction ρ X)).card ≤ Fintype.card P :=
    Finset.card_image_le.trans (by simp)
  have ht : ((D.targetRequests ρ X).image (D.targetObstruction ρ)).card ≤ h+h*(Fintype.card P+h) :=
    Finset.card_image_le.trans (D.public_targetRequests_count_le F ρ X hX)
  have hu := Finset.card_union_le ((Finset.univ.erase ρ).image (D.otherObstruction ρ X))
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))
  change (((Finset.univ.erase ρ).image (D.otherObstruction ρ X)) ∪
    ((D.targetRequests ρ X).image (D.targetObstruction ρ))).card ≤ _
  rw [Nat.mul_add,Nat.mul_one]
  omega

include F in
omit [DecidableEq B] in
theorem public_targetTransversal_hits (hX : X.card ≤ h) :
    ∀ A ∈ D.allObstructions ρ X, Hits (D.targetTransversal ρ X) A := by
  classical
  intro A hA
  rcases Finset.mem_union.mp hA with h | h
  · obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp h
    have hne := (Finset.mem_erase.mp hπ).1
    obtain ⟨L,hL,hB⟩ := D.public_target_hits_other_obstruction F ρ X hX π (F.overlap π ρ hne)
    exact ⟨L,Finset.mem_union_right _ hL,hB⟩
  · obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp h
    exact ⟨L,D.targetTransversal_contains_A ρ X hL,Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩

include F in
omit [DecidableEq B] in
theorem public_choose_phase_avoiding_label {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (z : V) (hz : z ∉ L) :
    ∃ π, π ≠ ρ ∧ z ∈ D.special π ∧ Disjoint L (D.special π) := by
  classical
  by_cases hex : ∃ w ∈ L, D.block w=D.block z
  · obtain ⟨w,hw,hwz⟩ := hex
    have hne : z≠w := fun he => hz (he.symm ▸ hw)
    obtain ⟨π,θ,hπθ,hzπ,hwπ,hzθ,hwθ⟩ := F.separateTwice z w hne
    have avoid (τ : P) (hzτ : z ∈ D.special τ) (hwτ : w ∉ D.special τ) :
        Disjoint L (D.special τ) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      have hvz : D.block v = D.block z :=
        (D.specialRoot τ v hvs).trans (D.specialRoot τ z hzτ).symm
      have he := D.label_meets_block_once ρ X hL hv hw (hvz.trans hwz.symm)
      exact hwτ (he ▸ hvs)
    by_cases hπ : π=ρ
    · exact ⟨θ,fun e => hπθ (hπ.trans e.symm),hzθ,avoid θ hzθ hwθ⟩
    · exact ⟨π,hπ,hzπ,avoid π hzπ hwπ⟩
  · obtain ⟨π,θ,hπθ,hzπ,hzθ⟩ := F.specialTwice z
    have avoid (τ : P) (hzτ : z ∈ D.special τ) : Disjoint L (D.special τ) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact hex ⟨v,hv,(D.specialRoot τ v hvs).trans (D.specialRoot τ z hzτ).symm⟩
    by_cases hπ : π=ρ
    · exact ⟨θ,fun e => hπθ (hπ.trans e.symm),hzθ,avoid θ hzθ⟩
    · exact ⟨π,hπ,hzπ,avoid π hzπ⟩

include F in
omit [DecidableEq B] in
theorem public_incidenceTransversal_hits (hpos : 1≤h) {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (z : V) (hz : z ∉ L) :
    ∃ π, π ≠ ρ ∧ z ∈ D.special π ∧ Disjoint L (D.special π) ∧
      ∀ A ∈ D.allObstructions ρ X, Hits (D.incidenceTransversal L z π) A := by
  classical
  obtain ⟨π,hπ,hzπ,hd⟩ := D.public_choose_phase_avoiding_label F ρ X hL z hz
  refine ⟨π,hπ,hzπ,hd,?_⟩
  intro A hA
  have hdel : ({z} : Finset V).card ≤ h := by simpa using hpos
  rcases Finset.mem_union.mp hA with ha | ha
  · obtain ⟨θ,hθ,rfl⟩ := Finset.mem_image.mp ha
    by_cases he : θ=π
    · subst θ
      exact ⟨L,Finset.mem_insert_self _ _,D.label_hits_own_phase ρ X hL π hd⟩
    · obtain ⟨w,hw,houtside⟩ := D.public_exists_surviving_outside F π {z} hdel θ (F.overlap θ π he)
      have hlabel : ({w}:Finset V) ∈ D.singletonsOf (D.special π \ {z}) :=
        Finset.mem_image.mpr ⟨w,hw,rfl⟩
      have hB : ({w}:Finset V) ∈ D.outsideSingletons θ :=
        Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,houtside⟩,rfl⟩
      exact ⟨{w},Finset.mem_insert_of_mem hlabel,Finset.mem_union_left _ hB⟩
  · obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,houtside⟩ := D.public_exists_surviving_outside F π {z} hdel ρ (F.overlap ρ π hπ.symm)
    have hlabel : ({w}:Finset V) ∈ D.singletonsOf (D.special π \ {z}) :=
      Finset.mem_image.mpr ⟨w,hw,rfl⟩
    have hB : ({w}:Finset V) ∈ D.outsideSingletons ρ :=
      Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,houtside⟩,rfl⟩
    exact ⟨{w},Finset.mem_insert_of_mem hlabel,Finset.mem_union_left _ hB⟩

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_allowed_proper (hp : 2≤p) (l : D.Labels ρ X) :
    (D.allowedSet ρ X l)ᶜ.Nonempty := by
  classical
  have hc : 2 ≤ (D.special ρ).card := by rw [F.specialCard]; exact hp
  have hlt : 1 < (D.special ρ).card := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hlt
  by_cases hxL : x ∈ l.val
  · refine ⟨y,?_⟩
    intro hyL
    exact hxy (D.label_meets_block_once ρ X l.property hxL hyL
      ((D.specialRoot ρ x hx).trans (D.specialRoot ρ y hy).symm))
  · exact ⟨x,hxL⟩

include F in
omit [DecidableEq P] [DecidableEq B] in
theorem public_outsideSingletons_nonempty (hs : s=9*p) (hp : 2≤p) (hqpos : 0<q) (π : P) :
    (D.outsideSingletons π).Nonempty := by
  classical
  have hb : 0 < Fintype.card B := by rw [F.binCount,hs]; omega
  let _ : Nonempty B := Fintype.card_pos_iff.mp hb
  obtain ⟨b⟩ := ‹Nonempty B›
  have hq : 0 < (D.bin π b).card := hqpos.trans_le (F.binLower π b)
  obtain ⟨v,hv'⟩ := Finset.card_pos.mp hq
  have hn : v ∉ D.special π := fun he => Finset.disjoint_left.mp (D.specialBinDisjoint π b) he hv'
  exact ⟨{v},Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩⟩

include F in
omit [DecidableEq B] in
theorem public_indexedObstruction_nonempty (hs : s=9*p) (hp : 2≤p) (hqpos : 0<q) (i : D.ObstructionIndices ρ X) :
    (D.indexedObstruction ρ X i).Nonempty := by
  classical
  have h : i.val.Nonempty := by
    have hi := i.property
    rcases Finset.mem_union.mp hi with ho | ht
    · obtain ⟨π,_,he⟩ := Finset.mem_image.mp ho
      obtain ⟨v,hv⟩ := D.public_outsideSingletons_nonempty F hs hp hqpos π
      rw [← he]
      exact ⟨v,Finset.mem_union_left _ hv⟩
    · obtain ⟨L,_,he⟩ := Finset.mem_image.mp ht
      rw [← he]
      exact ⟨L,Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩
  obtain ⟨L,hL⟩ := h
  exact ⟨⟨L,D.allObstructions_allowed ρ X i hL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩⟩

end DoubleCritical.PhaseData
