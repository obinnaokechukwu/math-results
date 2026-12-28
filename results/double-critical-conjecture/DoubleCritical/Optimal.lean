module

public import DoubleCritical.Criticality

/-! # Optimal singleton classes
An adjacent pair saves two colors exactly when one optimum has both endpoints
as singleton classes. This implements the equivalence in manuscript §1 and
the nonempty-class vocabulary for unstable requests in §2–§4. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u}

/-- A color class of x contains exactly x; the representative guarantees
that it is not an unused color. -/
def SingletonClass {G : SimpleGraph V} {α : Type v} (C : G.Coloring α) (x : V) : Prop :=
  ∀ w : V, C w = C x → w = x

theorem optimal_surjective (G : SimpleGraph V) [Finite V] (C : G.Coloring (Fin (chi G))) :
    Function.Surjective C :=
  (SimpleGraph.chromaticNumber_eq_iff_forall_surjective (colorable_chi G)).mp
    (natCast_chi G).symm C

/-- A proper coloring with distinct singleton classes for the endpoints can
drop both of those used colors on deleting the endpoints. -/
theorem endpoint_critical_of_singletonClasses (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y) (C : G.Coloring (Fin (chi G)))
    (hx : SingletonClass C x) (hy : SingletonClass C y) :
    chi (deleteVertices G {x, y}) + 2 = chi G := by
  classical
  have hxy : C x ≠ C y := C.valid hadj
  let A : Finset (Fin (chi G)) := (Finset.univ.erase (C x)).erase (C y)
  have hmem (z : ({x, y}ᶜ : Set V)) : C z.val ∈ A := by
    have hz : z.val ≠ x ∧ z.val ≠ y := by
      constructor
      · intro he
        exact z.property (Set.mem_insert_iff.mpr (Or.inl he))
      · intro he
        exact z.property (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr he)))
    have h1 : C z.val ≠ C x := fun he => hz.1 (hx _ he)
    have h2 : C z.val ≠ C y := fun he => hz.2 (hy _ he)
    simp [A, h1, h2]
  let D : (deleteVertices G {x, y}).Coloring A := SimpleGraph.Coloring.mk
    (fun z => ⟨C z.val, hmem z⟩) (fun h he => C.valid h (congrArg Subtype.val he))
  have hcard : A.card = chi G - 1 - 1 := by
    have hymem : C y ∈ (Finset.univ : Finset (Fin (chi G))).erase (C x) := by
      simp [hxy.symm]
    simp [A, Finset.card_erase_of_mem hymem, Finset.card_erase_of_mem (Finset.mem_univ (C x))]
  have hupper : chi (deleteVertices G {x, y}) ≤ A.card := by
    simpa using chi_le_of_coloring (deleteVertices G {x, y}) D
  have hlow := chi_delete_pair_bound G x y
  have htwo : 2 ≤ chi G := by
    have h := G.two_le_chromaticNumber_of_adj hadj
    rw [← natCast_chi G] at h
    exact_mod_cast h
  omega

/-- Conversely restore the adjacent deleted endpoints in two fresh singleton
colors. No extra unused colors are necessary. -/
theorem exists_singletonClasses_of_endpoint_critical (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y)
    (h : chi (deleteVertices G {x, y}) + 2 = chi G) :
    ∃ C : G.Coloring (Fin (chi G)), SingletonClass C x ∧ SingletonClass C y := by
  classical
  have hxy : x ≠ y := G.ne_of_adj hadj
  obtain ⟨C⟩ := colorable_chi (deleteVertices G {x, y})
  let col : V → Fin (chi (deleteVertices G {x, y})) ⊕ Fin 2 :=
    fun z => if hx : z = x then Sum.inr 0
      else if hy : z = y then Sum.inr 1
      else Sum.inl (C ⟨z, by simp [hx, hy]⟩)
  have col_x : col x = Sum.inr 0 := by simp [col]
  have col_y : col y = Sum.inr 1 := by simp [col, hxy.symm]
  have col_other (z : V) (hzx : z ≠ x) (hzy : z ≠ y) :
      col z = Sum.inl (C ⟨z, by simp [hzx, hzy]⟩) := by
    simp only [col, dite_eq_right hzx, dite_eq_right hzy]
  let D : G.Coloring (Fin (chi (deleteVertices G {x, y})) ⊕ Fin 2) :=
    SimpleGraph.Coloring.mk col (by
      intro a b hab he
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact G.ne_of_adj hab (hax.trans hbx.symm)
      · by_cases hby : b = y
        · rw [hax, hby, col_x, col_y] at he
          exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj he)
        · rw [hax, col_x, col_other b hbx hby] at he
          cases he
      · by_cases hay : a = y
        · rw [hay, hbx, col_y, col_x] at he
          exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj he)
        · rw [hbx, col_x, col_other a hax hay] at he
          cases he
      · by_cases hay : a = y <;> by_cases hby : b = y
        · exact G.ne_of_adj hab (hay.trans hby.symm)
        · rw [hay, col_y, col_other b hbx hby] at he
          cases he
        · rw [hby, col_y, col_other a hax hay] at he
          cases he
        · apply C.valid (v := ⟨a, by simp [hax, hay]⟩)
            (w := ⟨b, by simp [hbx, hby]⟩) hab
          exact Sum.inl.inj (by
            simpa only [col, dite_eq_right hax, dite_eq_right hbx, dite_eq_right hay, dite_eq_right hby] using he))
  let e : (Fin (chi (deleteVertices G {x, y})) ⊕ Fin 2) ≃ Fin (chi G) :=
    Fintype.equivFinOfCardEq (by simpa using h)
  let E : G.Coloring (Fin (chi G)) := G.recolorOfEquiv e D
  refine ⟨E, ?_, ?_⟩
  · intro w he
    have hd : D w = D x := e.injective he
    change col w = col x at hd
    by_contra hwx
    by_cases hwy : w = y
    · rw [hwy, col_y, col_x] at hd
      exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inr.inj hd)
    · rw [col_other w hwx hwy, col_x] at hd
      cases hd
  · intro w he
    have hd : D w = D y := e.injective he
    change col w = col y at hd
    by_contra hwy
    by_cases hwx : w = x
    · rw [hwx, col_x, col_y] at hd
      exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj hd)
    · rw [col_other w hwx hwy, col_y] at hd
      cases hd

theorem endpoint_critical_iff_singletonClasses (G : SimpleGraph V) [Finite V]
    {x y : V} (hadj : G.Adj x y) :
    chi (deleteVertices G {x, y}) + 2 = chi G ↔
      ∃ C : G.Coloring (Fin (chi G)), SingletonClass C x ∧ SingletonClass C y := by
  constructor
  · exact exists_singletonClasses_of_endpoint_critical G hadj
  · rintro ⟨C, hx, hy⟩
    exact endpoint_critical_of_singletonClasses G hadj C hx hy

end DoubleCritical
