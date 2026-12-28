module

public import DoubleCritical.MarkedJoinPreservation
public import Mathlib.Logic.Equiv.Set

/-! Pull the complete marked profile back to the original finite graph.
The marked image is exactly the original enumeration, not a new set
of marks or an additional combinatorial hypothesis. -/

@[expose] public section
namespace DoubleCritical

universe u v w
variable {L : Type u} {M : Type v} {V : Type w}

noncomputable def markedEquivOfFinsetImage [Fintype L]
    (marks : Finset M) (f : L↪M) (h : marks=Finset.univ.map f) : L ≃ ↥marks := by
  let g : L→↥marks := fun x => ⟨f x,by
    rw [h]
    exact Finset.mem_map.mpr ⟨x,Finset.mem_univ x,rfl⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y he
    exact f.injective (congrArg (fun z : ↥marks => z.val) he)
  · intro y
    have hy : (y.val : M) ∈ Finset.univ.map f := Eq.mp (congrArg (fun s : Finset M => (y.val : M) ∈ s) h) y.property
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hy
    exact ⟨x,Subtype.ext hx⟩

@[simp] theorem markedEquivOfFinsetImage_val [Fintype L]
    (marks : Finset M) (f : L↪M) (h : marks=Finset.univ.map f) (x : L) :
    (markedEquivOfFinsetImage marks f h x).val=f x := rfl

theorem markedEquivOfFinsetImage_image [Fintype L]
    (marks : Finset M) (f : L↪M) (h : marks=Finset.univ.map f) (X : Finset L) :
    (fun y : ↥marks => y.val) '' (markedEquivOfFinsetImage marks f h '' (X:Set L)) =
      (X.map f:Set M) := by
  calc
    _ = (fun x : L => f x) '' (X:Set L) := Set.image_image (fun y : ↥marks => y.val) (markedEquivOfFinsetImage marks f h) (X : Set L)
    _ = _ := (Finset.coe_map f X).symm

theorem marked_profile_pullback [Finite V]
    (H : SimpleGraph L) (K : SimpleGraph M) (G : SimpleGraph V)
    (e : L↪M) (he : ∀ x y,H.Adj x y ↔ K.Adj (e x) (e y))
    (m : M↪V) (r : Set M→ℕ) (hp : MarkedProfile K G m r) :
    MarkedProfile H G (e.trans m) (fun X => r (e '' X)) := by
  refine ⟨fun x y => (he x y).trans (hp.1 (e x) (e y)),?_⟩
  intro X
  calc
    loss G ((e.trans m) '' X) = loss G (m '' (e '' X)) :=
      congrArg (loss G) (Set.image_image m e X).symm
    _ = r (e '' X) := hp.2 (e '' X)

theorem marked_min_profile_pullback [Finite L] [Finite M] [Finite V]
    (H : SimpleGraph L) (K : SimpleGraph M) (G : SimpleGraph V)
    (e : L↪M) (he : ∀ x y,H.Adj x y ↔ K.Adj (e x) (e y))
    (m : M↪V) (r : Set M→ℕ) (r₀ : Set L→ℕ)
    (hr : ∀ X : Set L,r (e '' X)=r₀ X)
    (hp : MarkedProfile K G m (fun Y => min (r Y+1) (chi (K.induce Y)))) :
    MarkedProfile H G (e.trans m) (fun X => min (r₀ X+1) (chi (H.induce X))) := by
  have h := marked_profile_pullback H K G e he m _ hp
  refine ⟨h.1,?_⟩
  intro X
  let iso : H.induce X ≃g K.induce (e '' X) :=
    { toEquiv := Equiv.Set.image e X e.injective
      map_rel_iff' := by
        intro x y
        exact (he x.val y.val).symm }
  rw [h.2 X]
  change min (r (e '' X)+1) (chi (K.induce (e '' X))) = min (r₀ X+1) (chi (H.induce X))
  rw [hr X,←chi_congr iso]

end DoubleCritical
