module

public import DoubleCritical.BitProperty
public import DoubleCritical.Relabel
public import DoubleCritical.Criticality

/-! # A stable extension of one factor extends its critical join (§2.3).
A proof of the general join version of the manuscript's two-vertex
bit extension: every new vertex sees all vertices of every other
factor. Joining the local extension to the other vertex-critical
factor gives exactly the required deletion-color bounds. -/

@[expose] public section

namespace DoubleCritical

universe u v w
variable {V : Type u} {W : Type v} {A : Type w}

def joinExtensionNeighborhood (N : A→Set V) (a : A) : Set (V⊕W) :=
    joinVertexSet (N a) Set.univ

def joinExtensionIso (P : SimpleGraph V) (H : SimpleGraph W) (N : A→Set V) :
    extensionGraph (join P H) (joinExtensionNeighborhood N) ≃g join (extensionGraph P N) H where
  toEquiv := {
    toFun := fun x=>match x with
      | Sum.inl (Sum.inl v)=>Sum.inl (Sum.inl v)
      | Sum.inl (Sum.inr w)=>Sum.inr w
      | Sum.inr a=>Sum.inl (Sum.inr a)
    invFun := fun x=>match x with
      | Sum.inl (Sum.inl v)=>Sum.inl (Sum.inl v)
      | Sum.inr w=>Sum.inl (Sum.inr w)
      | Sum.inl (Sum.inr a)=>Sum.inr a
    left_inv := by rintro ((x|y)|z) <;> rfl
    right_inv := by rintro ((x|y)|z) <;> rfl }
  map_rel_iff' := by
    rintro ((x|y)|z) ((a|b)|c) <;> rfl

/-- Every new vertex deletion in a genuine extension saves exactly one:
pick one of its neighbors and use the incident-edge loss-two condition. -/
theorem extension_new_vertex_critical (P : SimpleGraph V) [Finite V] [Finite A]
    (N : A→Set V) (h : IsExtension P N) (a : A) :
    chi (deleteVertices (extensionGraph P N) {Sum.inr a})+1=chi (extensionGraph P N) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  obtain ⟨z,hz⟩ := h.2.1 a
  have hpair := h.2.2.2.2 a z hz
  have hup := chi_delete_singleton_le_pair (extensionGraph P N) (Sum.inr a) (Sum.inl z)
  have hlo := chi_delete_singleton_bound (extensionGraph P N) (Sum.inr a)
  omega

theorem extension_join_other (P : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] [Finite A] (N : A→Set V)
    (hP : IsExtension P N) (hH : VertexCritical H) :
    IsExtension (join P H) (joinExtensionNeighborhood N) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A
  let J := join P H
  let E := extensionGraph J (joinExtensionNeighborhood N)
  let Q := extensionGraph P N
  let e := joinExtensionIso P H N
  have hchi : chi E=chi Q+chi H := (chi_congr e).trans (chi_join Q H)
  have hJ : chi J=chi P+chi H := chi_join P H
  have hextra : chi E=chi J+1 := by
    rw [hchi,hJ,hP.2.2.2.1]; omega
  refine ⟨hP.1,?_,vertexCritical_join P H hP.2.2.1 hH,hextra,?_⟩
  · intro a
    obtain ⟨z,hz⟩ := hP.2.1 a
    exact ⟨Sum.inl z,hz⟩
  · intro a z hz
    cases z with
    | inl x =>
      have he := chi_delete_pair_congr e (Sum.inr a) (Sum.inl (Sum.inl x))
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inl x)})=
        chi (deleteVertices (join Q H) {Sum.inl (Sum.inr a),Sum.inl (Sum.inl x)}) at he
      rw [chi_delete_join_pair_left] at he
      have hpair : chi (deleteVertices Q {Sum.inr a,Sum.inl x})+2=chi Q :=
        hP.2.2.2.2 a x hz
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inl x)})+2=chi E
      calc
        chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inl x)})+2 =
            (chi (deleteVertices Q {Sum.inr a,Sum.inl x}) + chi H)+2 := by rw [he]
        _ = (chi (deleteVertices Q {Sum.inr a,Sum.inl x})+2) + chi H :=
            Nat.add_right_comm _ _ _
        _ = chi Q + chi H := by rw [hpair]
        _ = chi E := hchi.symm
    | inr y =>
      have he := chi_delete_pair_congr e (Sum.inr a) (Sum.inl (Sum.inr y))
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inr y)})=
        chi (deleteVertices (join Q H) {Sum.inl (Sum.inr a),Sum.inr y}) at he
      rw [chi_delete_join_pair_cross] at he
      have ha : chi (deleteVertices Q {Sum.inr a})+1=chi Q :=
        extension_new_vertex_critical P N hP a
      have hy : chi (deleteVertices H {y})+1=chi H := hH.2 y
      change chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inr y)})+2=chi E
      calc
        chi (deleteVertices E {Sum.inr a,Sum.inl (Sum.inr y)})+2 =
            (chi (deleteVertices Q {Sum.inr a}) + chi (deleteVertices H {y}))+2 := by
          rw [he]
        _ = (chi (deleteVertices Q {Sum.inr a})+1) + (chi (deleteVertices H {y})+1) :=
            Nat.add_add_add_comm (chi (deleteVertices Q {Sum.inr a}))
              (chi (deleteVertices H {y})) 1 1
        _ = chi Q + chi H := by rw [ha,hy]
        _ = chi E := hchi.symm

theorem bit_property_join_extension (P : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] (β : V→Bool) (hbit : BitProperty P β) (hH : VertexCritical H) :
    IsExtension (join P H) (joinExtensionNeighborhood (bitNeighborhood β)) :=
    extension_join_other P H (bitNeighborhood β) (bitProperty_extension P β hbit) hH

end DoubleCritical
