module

public import DoubleCritical.HeadlineFromBase
public import DoubleCritical.RecognitionConditions
public import DoubleCritical.ProductGraph
public import DoubleCritical.Extension

/-! # §7 no-universal-vertex verification.
Every original phase vertex lies in a stable bin of a phase rooted in
another block, and a witness supplies a different nonneighbor. Joins
retain these nonneighbors inside each original copy. Added vertices
also have nonneighbors because the cell partition has at least two
cells. No conclusion about the actual simultaneous extension's
chromatic number or double-criticality is asserted here. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable [Nontrivial K]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

omit [Fintype P] [DecidableEq B] in
include H in
theorem phase_has_nonneighbor (hroot : Function.Surjective D.root) (hq : 2≤q) (v : V) :
    ∃ w : V,v≠w ∧ ¬D.graph.Adj v w := by
  classical
  obtain ⟨k,hk⟩ := exists_ne (D.block v)
  obtain ⟨π,hπ⟩ := hroot k
  have hv : v∉D.special π := fun he=>hk (hπ.symm.trans (D.specialRoot π v he).symm)
  obtain hs | ⟨b,hb⟩ := D.partition π v
  · exact (hv hs).elim
  · have hc : 1<(H.witness π b).card := by rw [H.witnessCard]; omega
    obtain ⟨x,y,hx,hy,hne⟩ := Finset.one_lt_card_iff.mp hc
    by_cases he : x=v
    · exact ⟨y,he ▸ hne,D.bin_stable π b v hb y (H.witnessSubset π b hy)⟩
    · exact ⟨x,(fun hvx => he hvx.symm),D.bin_stable π b v hb x (H.witnessSubset π b hx)⟩

omit [Fintype P] [DecidableEq B] in
include H in
theorem phase_no_universal (hroot : Function.Surjective D.root) (hq : 2≤q) :
    ∀ v : V,¬D.graph.IsUniversal v := by
  intro v hv
  obtain ⟨w,hne,hn⟩ := D.phase_has_nonneighbor H hroot hq v
  exact hn (hv hne)

end DoubleCritical.PhaseData

namespace DoubleCritical

universe u v w
variable {V : Type u} {A : Type v} {I : Type w}

theorem copyJoin_no_universal (G : SimpleGraph V) (h : ∀ x : V,¬G.IsUniversal x) :
    ∀ v : I×V,¬(ProductIsolation.copyJoin G).IsUniversal v := by
  intro ⟨i,x⟩ hv
  apply h x
  intro y hy
  have hh := hv (w:=(i,y)) (fun he=>hy (congrArg Prod.snd he))
  rcases hh with hi | ha
  · exact (hi rfl).elim
  · exact ha

theorem stable_extension_no_universal (J : SimpleGraph V) (N : A→Set V)
    (hold : ∀ x : V,¬J.IsUniversal x) (hnew : ∀ a : A,∃ b : A,a≠b) :
    ∀ v : V⊕A,¬(extensionGraph J N).IsUniversal v := by
  intro v hv
  cases v with
  | inl x =>
    apply hold x
    intro y hy
    exact hv (w:=Sum.inl y) (fun he=>hy (Sum.inl.inj he))
  | inr a =>
    obtain ⟨b,hne⟩ := hnew a
    exact hv (w:=Sum.inr b) (fun he=>hne (Sum.inr.inj he))

/-- A cover of more than two words by cells of at most two words
cannot consist of a single cell. The greedy cube schedule partitions
the words into exactly such cells. -/
theorem nontrivial_cells_of_cover {W : Type*} [Fintype W] [DecidableEq W]
    (cells : A→Finset W) (hc : ∀ a,(cells a).card≤2)
    (hcover : ∀ w : W,∃ a,w∈cells a) (hword : 2<Fintype.card W) :
    ∀ a : A,∃ b : A,a≠b := by
  classical
  intro a
  by_contra hn
  have hsub : (Finset.univ : Finset W)⊆cells a := by
    intro x _
    obtain ⟨b,hb⟩ := hcover x
    have he : a=b := by by_contra he; exact hn ⟨b,he⟩
    exact he.symm ▸ hb
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  exact (not_le_of_gt hword) (hle.trans (hc a))

end DoubleCritical
