module

public import DoubleCritical.Optimal

/-! # Stable extensions and blocking (manuscript §2.1)
The extension graph keeps the old graph and adds a stable vertex type with
specified neighborhoods. Every optimizer blocks some new vertex, and each
new vertex can be made the unique blocker. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

/-- Add a stable set A with prescribed neighborhoods in the old graph J. -/
def extensionGraph (J : SimpleGraph V) (N : A → Set V) : SimpleGraph (V ⊕ A) where
  Adj
    | Sum.inl x, Sum.inl y => J.Adj x y
    | Sum.inl x, Sum.inr a => x ∈ N a
    | Sum.inr a, Sum.inl x => x ∈ N a
    | Sum.inr _, Sum.inr _ => False
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact J.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro x
    cases x with
    | inl x => exact J.loopless.irrefl x
    | inr _ => exact id

/-- Source extension predicate: nonempty added stable set, each new vertex
has a neighbor, the base is vertex-critical, exactly one extra color is forced,
and every new-old incident edge saves two by deleting its endpoints. -/
def IsExtension (J : SimpleGraph V) (N : A → Set V) : Prop :=
  Nonempty A ∧ (∀ a : A, (N a).Nonempty) ∧ VertexCritical J ∧
    chi (extensionGraph J N) = chi J + 1 ∧
    ∀ (a : A) (z : V), z ∈ N a →
      chi (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}) + 2 =
        chi (extensionGraph J N)

/-- An optimal old coloring blocks a new vertex precisely when every old
color has a representative adjacent to that vertex. Optimum surjectivity
ensures every color is a nonempty class. -/
def Blocked {J : SimpleGraph V} (C : J.Coloring (Fin (chi J))) (N : A → Set V) (a : A) : Prop :=
  ∀ c : Fin (chi J), ∃ z : V, z ∈ N a ∧ C z = c

/-- A stable request is served by a nonempty class contained in its allowed set. -/
def Served {J : SimpleGraph V} {α : Type*} (C : J.Coloring α) (Q : Set V) : Prop :=
  ∃ v : V, ∀ w : V, C w = C v → w ∈ Q

/-- Restrict the same request vocabulary after vertex deletion: membership
is still measured in the old vertex type V. -/
def ServedAfterDeletion {J : SimpleGraph V} {X : Set V} {α : Type*}
    (C : (deleteVertices J X).Coloring α) (Q : Set V) : Prop :=
  ∃ v : (Xᶜ : Set V), ∀ w : (Xᶜ : Set V), C w = C v → w.val ∈ Q

/-- Blocking is exactly failure to serve the complementary request. -/
theorem blocked_iff_not_served {J : SimpleGraph V} [Finite V]
    (C : J.Coloring (Fin (chi J))) (N : A → Set V) (a : A) :
    Blocked C N a ↔ ¬ Served C (N a)ᶜ := by
  classical
  constructor
  · intro hb hs
    obtain ⟨v, hv⟩ := hs
    obtain ⟨z, hz, he⟩ := hb (C v)
    exact (hv z he) hz
  · intro hn c
    by_contra hno
    obtain ⟨v, hv⟩ := optimal_surjective J C c
    apply hn
    refine ⟨v, ?_⟩
    intro w hw hN
    exact hno ⟨w, hN, hw.trans hv⟩

/-- Lemma 2.1, first part. If no new vertex were blocked, all of them could
use old colors independently, since the added vertices are stable. -/
theorem exists_blocked_of_extra_color (J : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V) (hextra : chi (extensionGraph J N) = chi J + 1)
    (C : J.Coloring (Fin (chi J))) : ∃ a : A, Blocked C N a := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  by_contra hn
  have hav : ∀ a : A, ∃ c : Fin (chi J), ∀ z : V, z ∈ N a → C z ≠ c := by
    intro a
    by_contra hno
    apply hn
    refine ⟨a, ?_⟩
    intro c
    by_contra hnoz
    apply hno
    exact ⟨c, fun z hz he => hnoz ⟨z, hz, he⟩⟩
  choose col hcol using hav
  let D : (extensionGraph J N).Coloring (Fin (chi J)) :=
    SimpleGraph.Coloring.mk (Sum.elim C col) (by
      intro x y hadj he
      cases x with
      | inl x =>
        cases y with
        | inl y => exact C.valid hadj he
        | inr a => exact hcol a x hadj he
      | inr a =>
        cases y with
        | inl y => exact hcol a y hadj he.symm
        | inr b => exact hadj)
  have hle := (chi_le_iff_colorable (extensionGraph J N) (chi J)).mpr ⟨D⟩
  omega

/-- Restore a single old vertex using an extra color disjoint from the
palette of the graph remaining after deleting it. -/
noncomputable def restoreOne (J : SimpleGraph V) (z : V) {α : Type*}
    (C : (deleteVertices J {z}).Coloring α) : J.Coloring (α ⊕ Fin 1) := by
  classical
  let col : V → α ⊕ Fin 1 :=
    fun x => if h : x = z then Sum.inr 0 else Sum.inl (C ⟨x, by simpa using h⟩)
  refine SimpleGraph.Coloring.mk col ?_
  intro x y hadj he
  by_cases hx : x = z <;> by_cases hy : y = z
  · exact J.ne_of_adj hadj (hx.trans hy.symm)
  · simp [col, hx, hy] at he
  · simp [col, hx, hy] at he
  · change col x = col y at he
    have hcx : col x = Sum.inl (C ⟨x, by simpa using hx⟩) := by
      simp only [col, dite_eq_right hx]
    have hcy : col y = Sum.inl (C ⟨y, by simpa using hy⟩) := by
      simp only [col, dite_eq_right hy]
    rw [hcx, hcy] at he
    exact C.valid (v:=⟨x, by simpa using hx⟩) (w:=⟨y, by simpa using hy⟩)
      hadj (Sum.inl.inj he)

/-- Old retained vertex in the endpoint-deleted extension. -/
def extensionOldRetained (a : A) (z : V) (x : ({z}ᶜ : Set V)) :
    ({(Sum.inr a : V ⊕ A), Sum.inl z}ᶜ : Set (V ⊕ A)) :=
  ⟨Sum.inl x.val, by
    have hx : x.val ≠ z := fun e => x.property (Set.mem_singleton_iff.mpr e)
    intro hm
    rcases Set.mem_insert_iff.mp hm with he | he
    · cases he
    · exact hx (Sum.inl.inj (Set.mem_singleton_iff.mp he))⟩

/-- New retained vertex in the endpoint-deleted extension. -/
def extensionNewRetained (a : A) (z : V) (b : A) (hb : b ≠ a) :
    ({(Sum.inr a : V ⊕ A), Sum.inl z}ᶜ : Set (V ⊕ A)) :=
  ⟨Sum.inr b, by simp [hb]⟩

/-- Lemma 2.1, second part: deleting a and a neighbor z gives a coloring whose
restriction to J-z uses the full optimal palette. Restoring z alone in a fresh
color leaves every surviving added vertex unblocked. -/
theorem exists_optimal_blocking_only (J : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V) (h : IsExtension J N) (a : A) :
    ∃ C : J.Coloring (Fin (chi J)), Blocked C N a ∧
      ∀ b : A, b ≠ a → ¬ Blocked C N b := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  obtain ⟨z, hz⟩ := h.2.1 a
  let _ := Fintype.ofFinite ↥({(Sum.inr a : V ⊕ A), Sum.inl z}ᶜ : Set (V ⊕ A))
  have hcrit := h.2.2.1.2 z
  have hextra := h.2.2.2.1
  have hdel := h.2.2.2.2 a z hz
  let t := chi (deleteVertices J {z})
  have heq : chi (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}) = t := by
    dsimp [t]
    omega
  have hcolor : (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}).Colorable t := by
    rw [← heq]
    exact colorable_chi _
  obtain ⟨D⟩ := hcolor
  let Cminus : (deleteVertices J {z}).Coloring (Fin t) :=
    SimpleGraph.Coloring.mk (fun x => D (extensionOldRetained a z x)) (fun hadj => D.valid hadj)
  have hsurj : Function.Surjective Cminus := optimal_surjective (deleteVertices J {z}) Cminus
  let Cplus := restoreOne J z Cminus
  let e : (Fin t ⊕ Fin 1) ≃ Fin (chi J) :=
    Fintype.equivFinOfCardEq (by simpa [t] using hcrit)
  let C := J.recolorOfEquiv e Cplus
  have hnot : ∀ b : A, b ≠ a → ¬ Blocked C N b := by
    intro b hb hblock
    let c := D (extensionNewRetained a z b hb)
    obtain ⟨w, hwN, hwc⟩ := hblock (e (Sum.inl c))
    change e (Cplus w) = e (Sum.inl c) at hwc
    have hc : Cplus w = Sum.inl c := e.injective hwc
    change (if he : w = z then Sum.inr (0 : Fin 1)
        else Sum.inl (Cminus ⟨w, by simpa using he⟩)) = Sum.inl c at hc
    have hwz : w ≠ z := by
      intro he
      subst w
      rw [dite_eq_left rfl] at hc
      cases hc
    have hwcol : Cminus ⟨w, by simpa using hwz⟩ = c := by
      rw [dite_eq_right hwz] at hc
      exact Sum.inl.inj hc
    exact D.valid
      (show (deleteVertices (extensionGraph J N) {Sum.inr a, Sum.inl z}).Adj
        (extensionOldRetained a z ⟨w, by simpa using hwz⟩)
        (extensionNewRetained a z b hb) from hwN)
      hwcol
  obtain ⟨b, hb⟩ := exists_blocked_of_extra_color J N hextra C
  have hba : b = a := by by_contra hne; exact hnot b hne hb
  exact ⟨C, hba ▸ hb, hnot⟩

end DoubleCritical
