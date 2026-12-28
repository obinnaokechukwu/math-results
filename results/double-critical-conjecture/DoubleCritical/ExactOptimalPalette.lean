module

public import DoubleCritical.UniqueOptimalClasses

/-! Exact complete optimal palette; factored unchanged from the prior
source-only deterministic interface to avoid a dependency on later Lemma 5.2. -/

@[expose] public section
namespace DoubleCritical.PhaseData

open scoped BigOperators

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h k : ℕ}

/-- A literal complete palette for an optimum: one color per bin and one
per special vertex. The special color may contain additional ordinary
vertices, exactly as permitted by the manuscript. -/
structure ExactOptimalPalette (H : D.Conditions p s q h)
    (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k)) where
  phase : P
  palette : (B ⊕ (D.special phase)) ≃ Fin k
  ordinary : ∀ b : B,
    D.classVertices C (palette (Sum.inl b)) ⊆ D.bin phase b ∧
    H.witness phase b ⊆ D.classVertices C (palette (Sum.inl b))
  special : ∀ x : (D.special phase),C ⟨x.val,by simp⟩=palette (Sum.inr x)

variable (H : D.Conditions p s q h)

omit [Fintype P] in
/-- Existing exact optimum phase count supplies the actual classes.
Disjoint bins with nonempty witnesses give distinct ordinary colors;
the special clique gives distinct special colors and its disjointness
from each bin separates the two color families. Equal finite cardinality
then gives a genuine bijection, so no extra colors are hidden. -/
theorem exact_optimal_palette
    (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))
    (hs : s=9*p) (hk : k=p+s) : Nonempty (D.ExactOptimalPalette H C) := by
  classical
  obtain ⟨π,hm,hsp,hrep,_⟩ := D.optimal_phase_no_spare H C hs hk
  let f : B→Fin k := fun b=>Classical.choose (D.exact_optimal_bin_class H C π hm hsp hrep b)
  have hf (b : B) : D.classVertices C (f b)⊆D.bin π b ∧
      H.witness π b⊆D.classVertices C (f b) :=
    Classical.choose_spec (D.exact_optimal_bin_class H C π hm hsp hrep b)
  have hq : 0<q := by have hh:=H.largeParameters.2; omega
  have hnonempty (b : B) : (H.witness π b).Nonempty := by
    apply Finset.card_pos.mp
    rw [H.witnessCard]
    exact hq
  let g (x : (D.special π)) : Fin k := C ⟨x.val,by simp⟩
  have hg (x : (D.special π)) : x.val∈D.classVertices C (g x) :=
    (D.mem_classVertices_iff C (g x) x.val).mpr ⟨by simp,rfl⟩
  have hfinj : Function.Injective f := by
    intro b c he
    by_contra hbc
    obtain ⟨x,hx⟩ := hnonempty b
    have hxb : x∈D.bin π b := H.witnessSubset π b hx
    have hxc : x∈D.bin π c := (hf c).1 (he ▸ (hf b).2 hx)
    exact Finset.disjoint_left.mp (D.binsDisjoint π b c hbc) hxb hxc
  have hginj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    have ha : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Adj
      ⟨x.val,by simp⟩ ⟨y.val,by simp⟩ := D.special_clique π x.property y.property hxy
    exact C.valid ha he
  have hsep (b : B) (x : (D.special π)) : f b ≠ g x := by
    intro he
    have hx : x.val∈D.bin π b := (hf b).1 (he.symm ▸ hg x)
    exact Finset.disjoint_left.mp (D.specialBinDisjoint π b) x.property hx
  let e : (B ⊕ (D.special π)) → Fin k := Sum.elim f g
  have hinj : Function.Injective e := by
    intro x y he
    cases x with
    | inl b =>
      cases y with
      | inl c => exact congrArg Sum.inl (hfinj he)
      | inr z => exact False.elim (hsep b z he)
    | inr z =>
      cases y with
      | inl b => exact False.elim (hsep b z he.symm)
      | inr t => exact congrArg Sum.inr (hginj he)
  have hcard : Fintype.card (B ⊕ (D.special π))=Fintype.card (Fin k) := by
    rw [Fintype.card_sum,Fintype.card_coe,H.binCount,H.specialCard,Fintype.card_fin,hk]
    exact Nat.add_comm _ _
  let pal := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj,hcard⟩)
  exact ⟨⟨π,pal,hf,fun x=>rfl⟩⟩

end DoubleCritical.PhaseData
