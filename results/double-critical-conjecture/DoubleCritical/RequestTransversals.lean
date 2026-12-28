module

public import DoubleCritical.RequestBounds

/-! # Target and incidence transversals (Lemma 5.2).
The two-separator guarantee is used before excluding the target phase. A
label meets the root block at most once, hence the choice of a phase
containing z while disjoint from that entire label follows from the
separation of only one vertex pair. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

structure Separators (conditions : D.Conditions p s q h) where
  hpos : 1 ≤ h
  specialTwice : ∀ z : V, ∃ π θ, π ≠ θ ∧ z ∈ D.special π ∧ z ∈ D.special θ
  separateTwice : ∀ z w : V, z ≠ w → ∃ π θ, π ≠ θ ∧
    z ∈ D.special π ∧ w ∉ D.special π ∧ z ∈ D.special θ ∧ w ∉ D.special θ
  overlap : ∀ π θ, π ≠ θ → ((D.special π) ∩ (D.special θ)).card < p-h

variable (S : D.Separators H) (ρ : P) (X : Finset V)

def Hits (A B : Finset (Finset V)) : Prop := ∃ L, L ∈ A ∧ L ∈ B

noncomputable def targetTransversal :
    Finset (Finset V) := D.remainders ρ X ∪ D.singletonsOf (D.special ρ \ X)

omit [Fintype V] [Fintype P] [DecidableEq P] [DecidableEq B] in
theorem targetTransversal_contains_A :
    D.targetRequests ρ X ⊆ D.targetTransversal ρ X := by
  classical
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,rfl⟩)

omit [DecidableEq B] in
include H S in
theorem targetTransversal_hits (hX : X.card ≤ h) :
    ∀ A ∈ D.allObstructions ρ X, Hits (D.targetTransversal ρ X) A := by
  classical
  intro A hA
  rcases Finset.mem_union.mp hA with h | h
  · obtain ⟨π,hπ,rfl⟩ := Finset.mem_image.mp h
    have hne := (Finset.mem_erase.mp hπ).1
    obtain ⟨L,hL,hB⟩ := D.target_hits_other_obstruction H ρ X hX π (S.overlap π ρ hne)
    exact ⟨L,Finset.mem_union_right _ hL,hB⟩
  · obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp h
    exact ⟨L,D.targetTransversal_contains_A ρ X hL,Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)⟩

omit [Fintype P] [DecidableEq B] in
include H S in
/-- Choose a phase other than ρ containing z and avoiding L. -/
theorem choose_phase_avoiding_label {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (z : V) (hz : z ∉ L) :
    ∃ π, π ≠ ρ ∧ z ∈ D.special π ∧ Disjoint L (D.special π) := by
  classical
  by_cases hex : ∃ w ∈ L, D.block w=D.block z
  · obtain ⟨w,hw,hwz⟩ := hex
    have hne : z≠w := fun he => hz (he.symm ▸ hw)
    obtain ⟨π,θ,hπθ,hzπ,hwπ,hzθ,hwθ⟩ := S.separateTwice z w hne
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
  · obtain ⟨π,θ,hπθ,hzπ,hzθ⟩ := S.specialTwice z
    have avoid (τ : P) (hzτ : z ∈ D.special τ) : Disjoint L (D.special τ) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact hex ⟨v,hv,(D.specialRoot τ v hvs).trans (D.specialRoot τ z hzτ).symm⟩
    by_cases hπ : π=ρ
    · exact ⟨θ,fun e => hπθ (hπ.trans e.symm),hzθ,avoid θ hzθ⟩
    · exact ⟨π,hπ,hzπ,avoid π hzπ⟩

omit [Fintype P] [DecidableEq P] [DecidableEq B] in
/-- A label disjoint from a phase's special set hits that phase's
obstruction whether it is a singleton or a remainder. -/
theorem label_hits_own_phase {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (π : P) (hd : Disjoint L (D.special π)) : L ∈ D.otherObstruction ρ X π := by
  classical
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    have hn : v ∉ D.special π := fun hp => Finset.disjoint_left.mp hd (Finset.mem_singleton.mpr rfl) hp
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hd⟩)

noncomputable def incidenceTransversal (L : Finset V) (z : V) (π : P) :
    Finset (Finset V) := insert L (D.singletonsOf (D.special π \ {z}))

omit [DecidableEq B] in
include H S in
theorem incidenceTransversal_hits {L : Finset V} (hL : L ∈ D.allowedLabels ρ X)
    (z : V) (hz : z ∉ L) :
    ∃ π, π ≠ ρ ∧ z ∈ D.special π ∧ Disjoint L (D.special π) ∧
      ∀ A ∈ D.allObstructions ρ X, Hits (D.incidenceTransversal L z π) A := by
  classical
  obtain ⟨π,hπ,hzπ,hd⟩ := D.choose_phase_avoiding_label H S ρ X hL z hz
  refine ⟨π,hπ,hzπ,hd,?_⟩
  intro A hA
  have hdel : ({z} : Finset V).card ≤ h := by simpa using S.hpos
  rcases Finset.mem_union.mp hA with ha | ha
  · obtain ⟨θ,hθ,rfl⟩ := Finset.mem_image.mp ha
    by_cases he : θ=π
    · subst θ
      exact ⟨L,Finset.mem_insert_self _ _,D.label_hits_own_phase ρ X hL π hd⟩
    · obtain ⟨w,hw,houtside⟩ := D.exists_surviving_outside H π {z} hdel θ (S.overlap θ π he)
      have hlabel : ({w}:Finset V) ∈ D.singletonsOf (D.special π \ {z}) :=
        Finset.mem_image.mpr ⟨w,hw,rfl⟩
      have hB : ({w}:Finset V) ∈ D.outsideSingletons θ :=
        Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,houtside⟩,rfl⟩
      exact ⟨{w},Finset.mem_insert_of_mem hlabel,Finset.mem_union_left _ hB⟩
  · obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,houtside⟩ := D.exists_surviving_outside H π {z} hdel ρ (S.overlap ρ π hπ.symm)
    have hlabel : ({w}:Finset V) ∈ D.singletonsOf (D.special π \ {z}) :=
      Finset.mem_image.mpr ⟨w,hw,rfl⟩
    have hB : ({w}:Finset V) ∈ D.outsideSingletons ρ :=
      Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,houtside⟩,rfl⟩
    exact ⟨{w},Finset.mem_insert_of_mem hlabel,Finset.mem_union_left _ hB⟩

end DoubleCritical.PhaseData
