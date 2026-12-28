module

public import DoubleCritical.SimultaneousTarget

/-! # Lemma 2.2 new-old incident edge deletion.
Delete the new vertex a and its neighbor z in coordinate j. At a's
varying coordinate (if any), local availability for all other members
of a's cell comes either from its endpoint deletion or the optimum
blocking only a. At every fixed coordinate, availability of the
opposite bit serves all differing cells. At j use the local incident
deletion coloring, not an unrelated optimum. -/

@[expose] public section

namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

def incidentServedAt (a : Σ c,A c) (i : Fin n) (b : Σ c,A c) : Prop :=
    (a.1=b.1 ∧ D.cell a.1 i=none) ∨
      ∃ x y,D.cell a.1 i=some x ∧ D.cell b.1 i=some y ∧ x≠y

omit [Fintype V] [Fintype C] [(c : C) → Fintype (A c)] in
theorem incident_every_survivor_served (a b : Σ c,A c) (hne : b≠a) :
    ∃ i,D.incidentServedAt a i b := by
  classical
  by_cases hc:b.1=a.1
  · by_cases hv : ∃ i,D.cell a.1 i=none
    · obtain ⟨i,hi⟩ := hv
      exact ⟨i,Or.inl ⟨hc.symm,hi⟩⟩
    · rcases a with ⟨c,a⟩
      rcases b with ⟨e,b⟩
      change e=c at hc
      subst e
      have hs : Subsingleton (A c) := D.pointSingleton c (fun i hi=>hv ⟨i,hi⟩)
      let _ := hs
      exact (hne (congrArg (Sigma.mk c) (Subsingleton.elim b a))).elim
  · obtain ⟨i,x,y,hx,hy,hxy⟩ := (disjoint_iff_conflict _ _).mp (D.disjoint a.1 b.1 (fun h => hc h.symm))
    exact ⟨i,Or.inr ⟨x,y,hx,hy,hxy⟩⟩

omit [Fintype C] [DecidableEq C] in
theorem incident_local_choices (hbit : IsExtension J Nbit) (a : Σ c,A c) (j : Fin n) (z : V)
    (hz : z∈D.localNeighborhood a j) :
    ∀ i : Fin n,∃ K : (deleteVertices J (targetDeletedSet j {z} i)).Coloring
      (Fin (chi (deleteVertices J (targetDeletedSet j {z} i)))),
      ∀ b : Σ c,A c,b≠a → D.incidentServedAt a i b →
        ∃ k : Fin (chi (deleteVertices J (targetDeletedSet j {z} i))),
          ∀ y : ((targetDeletedSet j {z} i)ᶜ : Set V),y.val∈D.localNeighborhood b i → K y≠k := by
  classical
  rcases a with ⟨c,a⟩
  intro i
  by_cases hij:i=j
  · subst i
    rw [show targetDeletedSet j {z} j = ({z}:Set V) from by unfold targetDeletedSet; exact ite_eq_left rfl]
    cases hj : D.cell c j with
    | none =>
      have hz' : z∈D.lineNeighborhood c a := by simpa [localNeighborhood,hj] using hz
      obtain ⟨K,hK⟩ := endpoint_local_availability J (D.lineNeighborhood c) (D.lineExtension c j hj) a z hz'
      refine ⟨K,?_⟩
      rintro ⟨e,b⟩ hn (⟨he,_⟩|⟨x,_,hx,_,_⟩)
      · have he' : c=e := he
        subst e
        have hba : b≠a := fun he=>hn (congrArg (Sigma.mk c) he)
        obtain ⟨k,hk⟩ := hK b hba
        exact ⟨k,by simpa [localNeighborhood,hj] using hk⟩
      · rw [hj] at hx
        cases hx
    | some bit =>
      have hz' : z∈Nbit bit := by simpa [localNeighborhood,hj] using hz
      obtain ⟨K,hK⟩ := endpoint_local_availability J Nbit hbit bit z hz'
      refine ⟨K,?_⟩
      intro b _ hb
      rcases hb with ⟨_,hn⟩|⟨x,y,hx,hy,hxy⟩
      · rw [hj] at hn
        cases hn
      · have he : x=bit := Option.some.inj (hx.symm.trans hj)
        subst x
        obtain ⟨k,hk⟩ := hK y hxy.symm
        exact ⟨k,by simpa [localNeighborhood,hy] using hk⟩
  · rw [show targetDeletedSet j {z} i = (∅:Set V) from by unfold targetDeletedSet; exact ite_eq_right hij]
    cases hi : D.cell c i with
    | none =>
      obtain ⟨K,hK⟩ := intact_local_availability J (D.lineNeighborhood c) (D.lineExtension c i hi) a
      refine ⟨emptyDeletionOptimum J K,?_⟩
      rintro ⟨e,b⟩ hn (⟨he,_⟩|⟨x,_,hx,_,_⟩)
      · have he' : c=e := he
        subst e
        have hba : b≠a := fun he=>hn (congrArg (Sigma.mk c) he)
        obtain ⟨k,hk⟩ := hK b hba
        refine ⟨emptyDeletionRelabel J k,?_⟩
        intro y hy
        exact empty_deletion_available J (D.lineNeighborhood c) K b k hk y
          (by simpa [localNeighborhood,hi] using hy)
      · rw [hi] at hx
        cases hx
    | some bit =>
      obtain ⟨K,hK⟩ := intact_local_availability J Nbit hbit bit
      refine ⟨emptyDeletionOptimum J K,?_⟩
      intro b _ hb
      rcases hb with ⟨_,hn⟩|⟨x,y,hx,hy,hxy⟩
      · rw [hi] at hn
        cases hn
      · have he : x=bit := Option.some.inj (hx.symm.trans hi)
        subst x
        obtain ⟨k,hk⟩ := hK y hxy.symm
        refine ⟨emptyDeletionRelabel J k,?_⟩
        intro v hv
        exact empty_deletion_available J Nbit K y k hk v (by simpa [localNeighborhood,hy] using hv)

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem incident_removed_set (a : Σ c,A c) (j : Fin n) (z : V) :
    removedAll (targetDeletedSet j ({z}:Set V)) ({a}:Set (Σ c,A c)) =
      ({Sum.inr a,Sum.inl (j,z)}:Set ((Fin n×V)⊕(Σ c,A c))) := by
  classical
  ext v
  rcases v with ⟨i,x⟩|b
  · by_cases hi:i=j
    · subst i
      simp [removedAll,removedOld,targetDeletedSet,joinVertexSet]
    · simp [removedAll,removedOld,targetDeletedSet,joinVertexSet,hi]
  · simp [removedAll,removedOld,targetDeletedSet,joinVertexSet]

theorem simultaneous_incident_loss_two (hbit : IsExtension J Nbit)
    (a : Σ c,A c) (j : Fin n) (z : V) (hz : z∈D.localNeighborhood a j) :
    chi (deleteVertices D.simultaneousGraph {Sum.inr a,Sum.inl (j,z)})+2=chi D.simultaneousGraph := by
  classical
  choose old hav using D.incident_local_choices hbit a j z hz
  have hnew : ∀ b : (({a}:Set (Σ c,A c))ᶜ : Set (Σ c,A c)),∃ i,∃ k : Fin (chi (deleteVertices J (targetDeletedSet j {z} i))),
      D.available old b.val i k := by
    intro b
    have hne : b.val≠a := fun he =>
      (show b.val ∉ ({a}:Set (Σ c,A c)) from b.property) (Set.mem_singleton_iff.mpr he)
    obtain ⟨i,hi⟩ := D.incident_every_survivor_served a b.val hne
    obtain ⟨k,hk⟩ := hav i b.val hne hi
    exact ⟨i,k,hk⟩
  have h := D.assemble_optimal_palette_bound old hnew
  rw [target_palette_sum j {z},incident_removed_set a j z] at h
  have hcrit := hbit.2.2.1.2 z
  have hmass : n*chi J=(n-1)*chi J+chi J := by
    have hn : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by have := j.isLt; omega)
    calc
      n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn.symm
      _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
  have hchi := D.simultaneous_extra_color hbit
  rw [chi_copyJoin,Fintype.card_fin] at hchi
  have hlo := chi_delete_pair_bound D.simultaneousGraph
    (Sum.inr a) (Sum.inl (j,z))
  omega

end DoubleCritical.Cube.CellExtensions
