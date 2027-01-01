module

public import DoubleCriticalV2.Extension.DirectPaletteClasses
public import DoubleCriticalV2.Extension.LayoutNeighborhood

/-! Actual local obstruction and target coloring for the complete
reserved-cell layout of revised Theorem 2.1. All occurrence and request
data are the actual placed selectors. The old graph is a heterogeneous
join, not a product of equal factors. -/
@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

noncomputable def oneFactorDeletion {I : Type*} {V : I→Type*}
    (i : I) (X : Set (V i)) : ∀ j,Set (V j) := by
  classical
  exact fun j => if e : j=i then e.symm ▸ X else ∅

theorem oneFactorDeletion_same {I : Type*} {V : I→Type*}
    (i : I) (X : Set (V i)) : oneFactorDeletion i X i=X := by
  classical
  simp [oneFactorDeletion]

theorem oneFactorDeletion_other {I : Type*} {V : I→Type*}
    (i j : I) (X : Set (V i)) (hne : j≠i) : oneFactorDeletion i X j=∅ := by
  classical
  simp [oneFactorDeletion,hne]

/-- The target deleted in one factor is exactly that set's tagged
image in the actual old join, no accidental deletion in other factors. -/
theorem sigmaDeleted_oneFactor {I : Type*} {V : I→Type*}
    (i : I) (X : Set (V i)) :
    sigmaDeleted (oneFactorDeletion i X) =
      (fun x : V i => (⟨i,x⟩ : Σ j,V j)) '' X := by
  classical
  ext z
  rcases z with ⟨j,y⟩
  change y ∈ oneFactorDeletion i X j ↔
    (⟨j,y⟩ : Σ k,V k) ∈ (fun x : V i => (⟨i,x⟩ : Σ k,V k)) '' X
  by_cases h : j=i
  · subst j
    rw [oneFactorDeletion_same]
    constructor
    · intro hy
      exact ⟨y,hy,rfl⟩
    · rintro ⟨x,hx,he⟩
      have he' : x=y := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      exact he' ▸ hx
  · rw [oneFactorDeletion_other i j X h]
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨x,hx,he⟩
      exact h (congrArg Sigma.fst he).symm

namespace TargetLayout

variable {n : ℕ} {I : Type*} {V : I→Type*} {T : Type*}
variable {J : T→Type*} {L : T→Type*} {B : ∀ t,J t→Finset (L t)}
variable (slot : Fin n↪I) (factor : T→I)
variable (D : TargetLayout B (targetBits slot factor))
variable (Q : ∀ t,L t→Set (V (factor t)))
variable (F : ∀ i,SimpleGraph (V i)) (X : ∀ t,Set (V (factor t)))

/-- Exactly the local selection required by the extra-color mechanism.
The parent of the selected word determines a genuine request block.
Meeting an entirely unserved block forces one active unserved
request. For a leftover point, the target condition is vacuous. -/
theorem layout_local_selection
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (C : ∀ i,(F i).Coloring (Fin (chi (F i)))) (w : Word n) :
    ∃ a : D.Occurrence,Matches (D.box a) w ∧
      ∀ i (U : Set (V i)),D.directTarget slot factor Q a=some ⟨i,U⟩ →
        ¬ Served (C i) U := by
  classical
  obtain ⟨parent,hparent⟩ := D.schedule.partition_cover w
  rcases parent with t|y
  · obtain ⟨g,hg⟩ := (hReq t).obstruction (C (factor t))
    obtain ⟨l,hl,ha⟩ := D.target_active_transversal t w hparent g
    obtain ⟨a,he,hm⟩ := ha
    refine ⟨Sum.inl ⟨t,a⟩,hm,?_⟩
    intro i U h
    have hu : (⟨factor t,Q t ((D.placed t).label a)⟩ : Σ j,Set (V j)) =
        ⟨i,U⟩ := Option.some.inj h
    have hi : factor t=i := congrArg Sigma.fst hu
    subst i
    have hU : Q t ((D.placed t).label a)=U := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    rw [←hU,he]
    exact hg l hl
  · refine ⟨Sum.inr y,hparent,?_⟩
    intro i U h
    cases h

variable (β : ∀ k,V (slot k)→Bool)
variable [Fintype I] [∀ i,Fintype (V i)] [Fintype T]

theorem layout_extra_of_requests
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t)) :
    chi (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β)) =
      chi (sigmaJoin F)+1 := by
  let _ : Finite D.Occurrence := D.occurrence_finite
  exact direct_extra_from_local_selection F slot β hbit D.box
    (D.directTarget slot factor Q) (D.directTarget_free slot factor Q)
    (D.layout_local_selection slot factor Q F X hReq)

omit [Fintype I] [Fintype T] in
/-- Construct every actual local palette for deletion of a selected
target. Only the selected target factor uses its supplied deletion
optimum. All other designated factors obtain intact bit classes, and
inactive occurrences disagree outside the selected target factor. -/
theorem layout_target_palette
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (t : T) :
    let Y := oneFactorDeletion (factor t) (X t)
    ∃ C : ∀ i,(deleteVertices (F i) (Y i)).Coloring
        (Fin (chi (deleteVertices (F i) (Y i)))),
      ∀ a : D.Occurrence,RetainedAvoidance F (D.neighborhood slot factor Q β) Y C a := by
  classical
  let Y := oneFactorDeletion (factor t) (X t)
  obtain ⟨C₀,U,hU,hserve⟩ := (hReq t).target
  have ht :
      ∃ C : (deleteVertices (F (factor t)) (Y (factor t))).Coloring
          (Fin (chi (deleteVertices (F (factor t)) (Y (factor t))))),
        ∀ l∈U,ServedAfterDeletion C (Q t l) := by
    have he : Y (factor t)=X t := oneFactorDeletion_same (factor t) (X t)
    rw [he]
    exact ⟨C₀,hserve⟩
  obtain ⟨Ct,hCt⟩ := ht
  obtain ⟨w,hw,hlabels,_⟩ := D.target_word t U hU
  have hs (k : Fin n) (hne : slot k≠factor t) :
      ∃ C : (deleteVertices (F (slot k)) (Y (slot k))).Coloring
          (Fin (chi (deleteVertices (F (slot k)) (Y (slot k))))),
        ServedAfterDeletion C (bitNeighborhood (β k) (w k)) := by
    have he : Y (slot k)=∅ := oneFactorDeletion_other (factor t) (slot k) (X t) hne
    rw [he]
    exact intact_bit_palette_after_empty (hbit k) (w k)
  obtain ⟨C,hC,hbits⟩ := choose_bit_palettes_except F slot β Y w (factor t) Ct hs
  refine ⟨C,?_⟩
  intro a
  by_cases hm : Matches (D.box a) w
  · obtain ⟨o,ho⟩ := D.active_target_occurrence slot factor t w hw a hm
    subst a
    have hl : (D.placed t).label o∈U := hlabels ⟨o,rfl,hm⟩
    have hv : ServedAfterDeletion (C (factor t)) (Q t ((D.placed t).label o)) := by
      rw [hC]
      exact hCt _ hl
    exact retained_target_class F slot β D.box (D.directTarget slot factor Q)
      (D.directTarget_free slot factor Q) Y C (Sum.inl ⟨t,o⟩)
      (factor t) (Q t ((D.placed t).label o)) rfl hv
  · obtain ⟨k,b,hfix,hne,haway⟩ := D.inactive_target_other_factor slot factor t w hw a hm
    exact retained_inactive_bit_class F slot β D.box (D.directTarget slot factor Q)
      Y C a k w b hfix hne (hbits k haway)

/-- Every specified actual target gains exactly one relative to its
old loss. Both the extra-color equality and local palette witnesses are
derived from the very same placed selectors and request conditions. -/
theorem layout_target_loss_gain
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (t : T) :
    loss (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β))
      (joinVertexSet ((fun x : V (factor t) => (⟨factor t,x⟩ : Σ i,V i)) '' X t) ∅) =
      loss (sigmaJoin F) ((fun x : V (factor t) => (⟨factor t,x⟩ : Σ i,V i)) '' X t)+1 := by
  let _ : Finite D.Occurrence := D.occurrence_finite
  let Y := oneFactorDeletion (factor t) (X t)
  obtain ⟨C,hC⟩ := D.layout_target_palette slot factor Q F X β hbit hReq t
  have hh := sigma_extension_loss_gain F (D.neighborhood slot factor Q β) Y
    (D.layout_extra_of_requests slot factor Q F X β hbit hReq) C (fun a => hC a.val)
  simpa only [Y,sigmaDeleted_oneFactor] using hh

end TargetLayout
end DoubleCritical.V2
