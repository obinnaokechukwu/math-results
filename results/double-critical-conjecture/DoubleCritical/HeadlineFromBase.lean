module

public import DoubleCritical.Criticality
public import DoubleCritical.Relabel

/-! # §7 outer headline closure from the one explicit base graph.
This is a conditional reduction, not a proof of Theorem 1.1 on its own:
the exact kStar base graph with no universal vertex must still be
constructed using the preceding special-set, probability and extension
arguments. Cones then give every larger chromatic number and exactly
one universal vertex at kStar+1. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

theorem join_universal_left (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    (join G H).IsUniversal (Sum.inl x) ↔ G.IsUniversal x := by
  constructor
  · intro hu y hy
    exact hu (fun he=>hy (Sum.inl.inj he))
  · intro hu z hz
    cases z with
    | inl y => exact hu (fun he=>hz (congrArg Sum.inl he))
    | inr y => exact join_adj_cross G H x y

theorem join_universal_right (G : SimpleGraph V) (H : SimpleGraph W) (x : W) :
    (join G H).IsUniversal (Sum.inr x) ↔ H.IsUniversal x := by
  constructor
  · intro hu y hy
    exact hu (fun he=>hy (Sum.inr.inj he))
  · intro hu z hz
    cases z with
    | inl y => exact join_adj_cross_rev G H y x
    | inr y => exact hu (fun he=>hz (congrArg Sum.inr he))

theorem cone_unique_universal (G : SimpleGraph V) (hn : ∀ x : V,¬G.IsUniversal x) :
    ∃! x : V⊕PUnit.{v+1}, (cone G).IsUniversal x := by
  refine ⟨Sum.inr PUnit.unit,?_ ,?_⟩
  · apply (join_universal_right G (⊥:SimpleGraph PUnit.{v+1}) PUnit.unit).mpr
    intro y hy
    exact (hy (Subsingleton.elim _ _)).elim
  · intro z hz
    cases z with
    | inl x => exact (hn x ((join_universal_left G (⊥:SimpleGraph PUnit.{v+1}) x).mp hz)).elim
    | inr x => exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem cone_counterexample_succ (k : ℕ) (h : CounterexampleAt k) : CounterexampleAt (k+1) := by
  obtain ⟨n,G,hDC,hG,hk⟩ := h
  let _ : Nonempty (Fin n) := hDC.1.nonempty
  let C : SimpleGraph (Fin n⊕PUnit.{1}) := cone G
  exact counterexampleAt_of_finite C (k+1) ((doubleCritical_cone_iff G).mpr hDC)
    (fun he=>hG ((cone_complete_iff G).mp he)) (by rw [show C=cone G from rfl,chi_cone,hk])

theorem all_counterexamples_above (k : ℕ) (h : CounterexampleAt k) :
    ∀ j : ℕ,k≤j → CounterexampleAt j := by
  have hs : ∀ d : ℕ,CounterexampleAt (k+d) := by
    intro d
    induction d with
    | zero => simpa using h
    | succ d ih =>
      rw [Nat.add_succ]
      exact cone_counterexample_succ (k+d) ih
  intro j hj
  have hsum : k+(j-k)=j := Nat.add_sub_of_le hj
  exact hsum ▸ hs (j-k)

theorem relabel_counterexample_no_universal (G : SimpleGraph V) [Finite V] (k : ℕ)
    (hDC : IsDoubleCritical G) (hG : G≠⊤) (hk : chi G=k)
    (hu : ∀ x : V,¬G.IsUniversal x) :
    ∃ n : ℕ,∃ H : SimpleGraph (Fin n),
      IsDoubleCritical H ∧ H≠⊤ ∧ chi H=k ∧ ∀ x : Fin n,¬H.IsUniversal x := by
  classical
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let H := G.overFin (n:=n) rfl
  let e : G≃g H := G.overFinIso (n:=n) rfl
  refine ⟨n,H,doubleCritical_of_iso e hDC,noncomplete_of_iso e hG,(chi_congr e).symm.trans hk,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := e.toEquiv.surjective x
  exact hu z ((universal_congr e z).mpr hx)

theorem relabel_counterexample_one_universal (G : SimpleGraph V) [Finite V] (k : ℕ)
    (hDC : IsDoubleCritical G) (hG : G≠⊤) (hk : chi G=k)
    (hu : ∃! x : V,G.IsUniversal x) :
    ∃ n : ℕ,∃ H : SimpleGraph (Fin n),
      IsDoubleCritical H ∧ H≠⊤ ∧ chi H=k ∧ ∃! x : Fin n,H.IsUniversal x := by
  classical
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let H := G.overFin (n:=n) rfl
  let e : G≃g H := G.overFinIso (n:=n) rfl
  obtain ⟨x,hx,huniq⟩ := hu
  refine ⟨n,H,doubleCritical_of_iso e hDC,noncomplete_of_iso e hG,(chi_congr e).symm.trans hk,
    ⟨e x,(universal_congr e x).mp hx,?_⟩⟩
  intro y hy
  obtain ⟨z,rfl⟩ := e.toEquiv.surjective y
  exact congrArg e (huniq z ((universal_congr e z).mpr hy))

theorem headline_of_explicit_base (G : SimpleGraph V) [Finite V]
    (hDC : IsDoubleCritical G) (hk : chi G=kStar)
    (hu : ∀ x : V,¬G.IsUniversal x) : MainCounterexampleClaim := by
  let _ : Nonempty V := hDC.1.nonempty
  have hn : G≠⊤ := by
    intro he
    obtain ⟨x⟩ := ‹Nonempty V›
    exact hu x (SimpleGraph.eq_top_iff_forall_isUniversal.mp he x)
  let _ : Fintype V := Fintype.ofFinite V
  let C : SimpleGraph (V⊕PUnit.{1}) := cone G
  refine ⟨all_counterexamples_above kStar (counterexampleAt_of_finite G kStar hDC hn hk),
    relabel_counterexample_no_universal G kStar hDC hn hk hu,?_⟩
  exact relabel_counterexample_one_universal C (kStar+1)
    ((doubleCritical_cone_iff G).mpr hDC)
    (fun he=>hn ((cone_complete_iff G).mp he))
    (by rw [show C=cone G from rfl,chi_cone,hk])
    (cone_unique_universal G hu)

end DoubleCritical
