module

public import DoubleCriticalV2.Realization.PublicRequestTransversals
public import DoubleCriticalV2.Realization.PublicFollowObstructions
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K) {β : K→Bool} {p s q h : ℕ}
variable (F : D.PublicRequestFacts β p s q h)

include F in
omit [Nonempty P] in
omit [DecidableEq P] [DecidableEq B] in
theorem public_displayed_target_labels_served (ρ : P) (X : Finset V) (hq : h<q) (hX : X.card≤h)
    {L : Finset V} (hL : L ∈ D.targetTransversal ρ X) :
    ServedAfterDeletion (D.displayedDeletionColoring ρ X) (L : Set V) := by
  classical
  rcases Finset.mem_union.mp hL with hrem | hspecial
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hrem
    have hc := D.public_remainder_card_ge F ρ X hX (L:=D.bin ρ b \ X) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
    exact D.displayed_bin_remainder_served ρ X b (Finset.card_pos.mp (by omega))
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hspecial
    simpa only [Finset.coe_singleton] using D.displayed_special_singleton_served ρ X hz

include F in
omit [DecidableEq P] [DecidableEq B] [Nonempty P] in
theorem public_displayed_optimal_card
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X∩D.special π).card) :
    Fintype.card (↥(D.special π \ X : Finset V) ⊕ B) =
      chi (deleteVertices D.graph (X : Set V)) := by
  rw [Fintype.card_sum,Fintype.card_coe,F.binCount,Finset.card_sdiff,F.specialCard]
  have hl := loss_add_deleted_chi D.graph (X : Set V)
  rw [F.lossExact X hX,F.chiExact,hmax] at hl
  have hr : (X∩D.special π).card≤p := by
    rw [←F.specialCard π]
    exact Finset.card_le_card Finset.inter_subset_right
  omega

include F in
noncomputable def public_displayedOptimum
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X∩D.special π).card) :
    (deleteVertices D.graph (X : Set V)).Coloring
      (Fin (chi (deleteVertices D.graph (X : Set V)))) :=
  (deleteVertices D.graph (X : Set V)).recolorOfEquiv
    (Fintype.equivFinOfCardEq (D.public_displayed_optimal_card F π X hX hmax))
    (D.displayedDeletionColoring π X)

omit [DecidableEq P] [DecidableEq B] [Nonempty P] in
theorem public_served_by_displayed_optimum
    (π : P) (X : Finset V) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X∩D.special π).card)
    (L : Set V) (hL : ServedAfterDeletion (D.displayedDeletionColoring π X) L) :
    ServedAfterDeletion (D.public_displayedOptimum F π X hX hmax) L := by
  obtain ⟨v,hv⟩ := hL
  refine ⟨v,?_⟩
  intro w he
  let e := Fintype.equivFinOfCardEq (D.public_displayed_optimal_card F π X hX hmax)
  unfold public_displayedOptimum at he
  change e (D.displayedDeletionColoring π X w)=e (D.displayedDeletionColoring π X v) at he
  exact hv w (e.injective he)

variable (ρ : P) (X : Finset V)

include F in
omit [Nonempty P] in
theorem public_requestConditions (hs : s=9*p) (hp : 2≤p) (hpos : 1≤h)
    (hq : h+32<q) (hX : X.card≤h)
    (hmax : D.recognitionCount X=(X∩D.special ρ).card)
    (hdef : chi (D.graph.induce (X : Set V))>D.recognitionCount X) :
    RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) := by
  classical
  have hqpos : 0<q := by omega
  have hq0 : 32<q := by omega
  constructor
  · exact D.public_allowed_proper F ρ X hp
  · exact D.public_indexedObstruction_nonempty F ρ X hs hp hqpos
  · intro C
    let C' : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin (chi D.graph)) :=
      SimpleGraph.Coloring.mk (fun x => C x.val) (fun h he => C.valid h he)
    obtain ⟨π,f,G⟩ := F.followed C'
    have hex : ∃ A∈D.allObstructions ρ X,∀ L∈A,¬D.ServesLabel C' L := by
      by_cases hne : π=ρ
      · subst π
        obtain ⟨L,hL,hfail⟩ := D.public_target_phase_some_request_fails C' ρ X f G
          (by simpa [hmax] using hdef)
        refine ⟨D.targetObstruction ρ L,Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨L,hL,rfl⟩),?_⟩
        intro M hM
        rcases Finset.mem_union.mp hM with ho|hi
        · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ho
          exact D.public_outside_singleton_unserved C' ρ f G hq0 (Finset.mem_sdiff.mp hz).2
        · simpa [Finset.mem_singleton.mp hi] using hfail
      · refine ⟨D.otherObstruction ρ X π,Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨π,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,rfl⟩),?_⟩
        exact fun _ hL => D.public_other_obstruction_unserved C' F ρ π X hne f G hq0 hL
    obtain ⟨A,hA,hfail⟩ := hex
    refine ⟨⟨A,hA⟩,?_⟩
    intro l hl hserved
    apply hfail l.val (Finset.mem_filter.mp hl).2
    obtain ⟨v,hv⟩ := hserved
    refine ⟨C v,⟨v,(D.class_emptyDeletion_iff C' v (C v)).mpr rfl⟩,?_⟩
    intro w hw
    exact hv w ((D.class_emptyDeletion_iff C' w (C v)).mp hw)
  · refine ⟨D.public_displayedOptimum F ρ X hX hmax,
      {l : D.Labels ρ X | l.val∈D.targetTransversal ρ X},
      D.lift_hits_transversal ρ X _ (D.public_targetTransversal_hits F ρ X hX),?_⟩
    intro l hl
    exact D.public_served_by_displayed_optimum F ρ X hX hmax (D.allowedSet ρ X l)
      (D.public_displayed_target_labels_served F ρ X (by omega) hX hl)
  · intro l z hz
    obtain ⟨π,_,hzπ,_,hhit⟩ := D.public_incidenceTransversal_hits F ρ X hpos l.property z hz
    let Y : Finset V := {z}
    have hY : Y.card≤h := by simpa [Y] using hpos
    have hπ := D.singleton_recognition_max π hzπ
    have hYset : (Y : Set V)={z} := by simp [Y]
    refine ⟨{a : D.Labels ρ X | a.val∈D.incidenceTransversal l.val z π},
      Finset.mem_insert_self _ _,D.lift_hits_transversal ρ X _ hhit,?_⟩
    rw [←hYset]
    refine ⟨D.public_displayedOptimum F π Y hY hπ,?_⟩
    intro a ha hne
    rcases Finset.mem_insert.mp ha with he|hm
    · exact (hne (Subtype.ext he)).elim
    · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
      have hserve := D.displayed_special_singleton_served π Y hw
      exact D.public_served_by_displayed_optimum F π Y hY hπ (D.allowedSet ρ X a)
        (by simpa [allowedSet,←he] using hserve)

include F in
/-- Lemma 4.2, exact finite request list and bounds, using only the
public phase graph and partition conclusions. The numeric hypotheses
are the displayed contextual inequalities (also valid at d=96). -/
theorem lemma42_public
    (hs : s=9*p) (hp : 2≤p) (hpos : 1≤h) (hq : h+32<q) (hX : X.card≤h)
    (hdef : chi (D.graph.induce (X : Set V))>D.recognitionCount X) :
    ∃ ρ : P,
      RequestConditions D.graph (X : Set V) (D.indexedObstruction ρ X) (D.allowedSet ρ X) ∧
      Fintype.card (D.Labels ρ X)≤Fintype.card V+h ∧
      Fintype.card (D.ObstructionIndices ρ X)≤Fintype.card P+h*(Fintype.card P+h+1) := by
  obtain ⟨ρ,hmax⟩ := D.exists_max_phase X
  refine ⟨ρ,D.public_requestConditions F ρ X hs hp hpos hq hX hmax hdef,?_,?_⟩
  · simpa using D.allowedLabels_count_le ρ X hX
  · simpa using D.public_obstruction_count_le F ρ X hX

include F in
/-- Literal existential finite request family, with nonempty labels
and list. The context q-h>32 and p≥2 follows from the manuscript's
displayed parameter choice (including the unmarked d=96 branch). -/
theorem lemma42_public_requests (hs : s=9*p) (hp : 2≤p) (hpos : 1≤h)
    (hq : h+32<q) (hX : X.card≤h)
    (hdef : chi (D.graph.induce (X : Set V))>D.recognitionCount X) :
    ∃ (L I : Type u) (_ : Fintype L) (_ : Fintype I)
      (_ : Nonempty L) (_ : Nonempty I) (Q : L→Set V) (A : I→Finset L),
      RequestConditions D.graph (X : Set V) A Q ∧
      Fintype.card L≤Fintype.card V+h ∧
      Fintype.card I≤Fintype.card P+h*(Fintype.card P+h+1) := by
  obtain ⟨ρ,hReq,hL,hI⟩ := D.lemma42_public F X hs hp hpos hq hX hdef
  obtain ⟨C⟩ := colorable_chi D.graph
  obtain ⟨i,_⟩ := hReq.obstruction C
  obtain ⟨l,_⟩ := hReq.block_nonempty i
  exact ⟨D.Labels ρ X,D.ObstructionIndices ρ X,inferInstance,inferInstance,
    ⟨l⟩,⟨i⟩,D.allowedSet ρ X,D.indexedObstruction ρ X,hReq,hL,hI⟩

end DoubleCritical.PhaseData

namespace DoubleCriticalV2

open DoubleCritical DoubleCritical.ProductIsolation

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]

/-- Revised Lemma 4.2 in the manuscript's parameterization. This
requires the preceding public partition conclusion, not the
probabilistic realization certificates. -/
theorem lemma42 {d h : ℕ} (D : PhaseData V P B K) (β : K→Bool)
    (F : D.PublicRequestFacts β (3^(d-1)) (9*3^(d-1)) (5*d) h)
    (hd : 2≤d) (hh : 3≤h) (hq : h+32<5*d)
    (X : Finset V) (hX : X.card≤h)
    (hdef : chi (D.graph.induce (X : Set V))>D.recognitionCount X) :
    ∃ (L I : Type u) (_ : Fintype L) (_ : Fintype I)
      (_ : Nonempty L) (_ : Nonempty I) (Q : L→Set V) (A : I→Finset L),
      RequestConditions D.graph (X : Set V) A Q ∧
      Fintype.card L≤Fintype.card V+h ∧
      Fintype.card I≤Fintype.card P+h*(Fintype.card P+h+1) := by
  have hp : 2≤(3:ℕ)^(d-1) := by
    have he : (3:ℕ)^1≤3^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpop := F.typePopulation false
  have hvpos : 0<((Finset.univ : Finset V).filter
      (fun v => β (D.block v)=false)).card := by omega
  obtain ⟨v,_⟩ := Finset.card_pos.mp hvpos
  obtain ⟨π,_,_,_,_⟩ := F.specialTwice v
  let _ : Nonempty P := ⟨π⟩
  exact D.lemma42_public_requests F X rfl hp (by omega) hq hX hdef

end DoubleCriticalV2
