module
public import SharpSparseBases.WitnessMatching

/-! # Partition of all injections by their actual intersection -/
@[expose] public section
namespace SharpSparseBases
universe u v

/-- The actual second-side endpoints whose position is used by the first injection. -/
def actualSlotDomain {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] (f : U ↪ Fin b) (g : V ↪ Fin b) : Finset V :=
  Finset.univ.filter fun x => g x ∈ injectionSlots f

theorem actualSlotDomain_mem {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] (f : U ↪ Fin b) (g : V ↪ Fin b) (x : V) :
    x ∈ actualSlotDomain f g ↔ g x ∈ injectionSlots f := by
  simp [actualSlotDomain]

theorem actualSlotPartner_exists {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] (f : U ↪ Fin b) (g : V ↪ Fin b)
    (x : {x // x ∈ actualSlotDomain f g}) : ∃ y : U, f y = g x.val := by
  have hx := (actualSlotDomain_mem f g x.val).mp x.property
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hx
  exact ⟨y,hy⟩

/-- Match each intersecting second endpoint to its unique first endpoint. -/
noncomputable def actualSlotPartner {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] (f : U ↪ Fin b) (g : V ↪ Fin b) :
    {x // x ∈ actualSlotDomain f g} ↪ U := by
  classical
  refine ⟨fun x => Classical.choose (actualSlotPartner_exists f g x),?_⟩
  intro x y h
  change Classical.choose (actualSlotPartner_exists f g x) =
    Classical.choose (actualSlotPartner_exists f g y) at h
  apply Subtype.ext
  apply g.injective
  exact (Classical.choose_spec (actualSlotPartner_exists f g x)).symm.trans
    ((congrArg f h).trans (Classical.choose_spec (actualSlotPartner_exists f g y)))

theorem actualSlotPartner_spec {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] (f : U ↪ Fin b) (g : V ↪ Fin b)
    (x : {x // x ∈ actualSlotDomain f g}) :
    f (actualSlotPartner f g x) = g x.val := Classical.choose_spec (actualSlotPartner_exists f g x)

/-- Any exact pattern is uniquely the pattern obtained from its realized injection. -/
theorem exactSlotMatch_domain {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] [DecidableEq V] (f : U ↪ Fin b)
    (T : Finset V) (m : {x // x ∈ T} ↪ U) (g : exactSlotMatch f T m) :
    actualSlotDomain f g.val = T := by
  classical
  ext x
  rw [actualSlotDomain_mem]
  constructor
  · intro h
    by_contra hx
    exact g.property.2 ⟨x,hx⟩ h
  · intro hx
    have hh := g.property.1 ⟨x,hx⟩
    exact Finset.mem_map.mpr ⟨m ⟨x,hx⟩,Finset.mem_univ _,hh.symm⟩

/-- Actual finite bijection: no possible injection is lost, and no exact
coincidence graph is counted twice. -/
noncomputable def exactSlotMatchPartition {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] [DecidableEq V] (f : U ↪ Fin b) :
    (Σ T : Finset V, Σ m : {x // x ∈ T} ↪ U, exactSlotMatch f T m) ≃ (V ↪ Fin b) :=
  Equiv.ofBijective (fun p => p.2.2.val) (by
    constructor
    · rintro ⟨T,m,g⟩ ⟨T',m',g'⟩ h
      have he : T = T' := (exactSlotMatch_domain f T m g).symm.trans
        ((congrArg (actualSlotDomain f) h).trans (exactSlotMatch_domain f T' m' g'))
      subst T'
      have hm : m = m' := by
        ext x
        apply f.injective
        have h1 := g.property.1 x
        have h2 := g'.property.1 x
        exact h1.symm.trans ((congrArg (fun e : V ↪ Fin b => e x.val) h).trans h2)
      subst m'
      have hg : g = g' := Subtype.ext h
      subst g'
      rfl
    · intro g
      let T := actualSlotDomain f g
      let m := actualSlotPartner f g
      refine ⟨⟨T,m,⟨g,?_,?_⟩⟩,rfl⟩
      · intro x
        exact (actualSlotPartner_spec f g x).symm
      · intro x hx
        exact x.property ((actualSlotDomain_mem f g x.val).mpr hx))

/-- Sum over realized injections can equivalently be partitioned by exact matchings. -/
theorem sum_exactSlotMatchPartition {U : Type u} {V : Type v} {b : ℕ}
    [Fintype U] [Fintype V] [DecidableEq V] (f : U ↪ Fin b) (p : (V ↪ Fin b) → ℝ) :
    (∑ g, p g) = ∑ T : Finset V, ∑ m : {x // x ∈ T} ↪ U, ∑ g : exactSlotMatch f T m, p g.val := by
  classical
  rw [← Fintype.sum_equiv (exactSlotMatchPartition f) (fun q => p q.2.2.val) p (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro T _
  rw [Fintype.sum_sigma]

end SharpSparseBases
