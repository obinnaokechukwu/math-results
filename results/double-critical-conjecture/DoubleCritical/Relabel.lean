module

public import DoubleCritical.Optimal

/-! # Finite graph relabeling
Endpoint deletion, double-criticality, completeness and universal vertices are
preserved by graph isomorphisms. This justifies the canonical Fin n headline
without restricting the mathematical scope. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An isomorphism takes complements of vertex sets to complements of their
images, and restricts to an isomorphism there. -/
def deleteIso (e : G ≃g H) (X : Set V) :
    deleteVertices G X ≃g deleteVertices H (e '' X) :=
  e.induce (by
    refine ⟨?_, e.toEquiv.injective.injOn, ?_⟩
    · intro x hx hx'
      obtain ⟨y, hy, he⟩ := hx'
      exact hx (e.toEquiv.injective he ▸ hy)
    · intro y hy
      obtain ⟨x, rfl⟩ := e.toEquiv.surjective y
      refine ⟨x, ?_, rfl⟩
      intro hx
      exact hy ⟨x, hx, rfl⟩)

theorem image_pair (e : G ≃g H) (x y : V) :
    e '' ({x, y} : Set V) = {e x, e y} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h : w = x ∨ w = y := by simpa using hw
    rcases h with rfl | rfl <;> simp
  · intro hz
    have h : z = e x ∨ z = e y := by simpa using hz
    rcases h with rfl | rfl
    · exact ⟨x, by simp, rfl⟩
    · exact ⟨y, by simp, rfl⟩

theorem chi_delete_pair_congr [Finite V] [Finite W] (e : G ≃g H) (x y : V) :
    chi (deleteVertices G {x, y}) = chi (deleteVertices H {e x, e y}) := by
  have h := chi_congr (deleteIso e ({x, y} : Set V))
  rw [image_pair] at h
  exact h

theorem doubleCritical_of_iso [Finite V] [Finite W] (e : G ≃g H)
    (h : IsDoubleCritical G) : IsDoubleCritical H := by
  refine ⟨e.connected_iff.mp h.1, ?_⟩
  intro a b hab
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective a
  obtain ⟨y, rfl⟩ := e.toEquiv.surjective b
  change chi (deleteVertices H {e x, e y}) + 2 = chi H
  rw [← chi_delete_pair_congr e x y, ← chi_congr e]
  exact h.2 x y (e.map_adj_iff.mp hab)

theorem noncomplete_of_iso (e : G ≃g H) (h : G ≠ ⊤) : H ≠ ⊤ := by
  intro hH
  apply h
  ext x y
  change G.Adj x y ↔ x ≠ y
  constructor
  · exact G.ne_of_adj
  · intro hxy
    apply e.map_adj_iff.mp
    have htop (a b : W) (hne : a ≠ b) : H.Adj a b := by
      rw [hH, SimpleGraph.top_adj]
      exact hne
    exact htop (e x) (e y) (fun he => hxy (e.toEquiv.injective he))

theorem universal_congr (e : G ≃g H) (x : V) :
    G.IsUniversal x ↔ H.IsUniversal (e x) := by
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective y
    apply e.map_adj_iff.mpr
    exact h (fun h' => hy (congrArg e h'))
  · intro h z hz
    apply e.map_adj_iff.mp
    exact h (fun h' => hz (e.toEquiv.injective h'))

/-- A counterexample on any finite vertex type yields the exact headline
representation on Fin n. -/
theorem counterexampleAt_of_finite (G : SimpleGraph V) [Finite V] (k : ℕ)
    (h : IsDoubleCritical G) (hn : G ≠ ⊤) (hk : chi G = k) :
    CounterexampleAt k := by
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let H := G.overFin (n := n) rfl
  let e : G ≃g H := G.overFinIso (n := n) rfl
  exact ⟨n, H, doubleCritical_of_iso e h, noncomplete_of_iso e hn,
    (chi_congr e).symm.trans hk⟩

end DoubleCritical
