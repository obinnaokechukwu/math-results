module

public import DoubleCritical.Extension

/-! # Bit property and the two-vertex extension
Manuscript Definition 2.3. The single-factor construction is proved here;
the general joined-factor version waits for exact optimal palette transport. -/

@[expose] public section

namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

/-- A stable extension costs at most one additional color. -/
theorem extension_chi_le (J : SimpleGraph V) [Finite V] [Finite A] (N : A → Set V) :
    chi (extensionGraph J N) ≤ chi J + 1 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  obtain ⟨C⟩ := colorable_chi J
  let D : (extensionGraph J N).Coloring (Fin (chi J) ⊕ Fin 1) :=
    SimpleGraph.Coloring.mk
      (Sum.elim (fun x => Sum.inl (C x)) (fun _ => Sum.inr 0)) (by
        intro x y h he
        cases x with
        | inl x =>
          cases y with
          | inl y => exact C.valid h (Sum.inl.inj he)
          | inr y => cases he
        | inr x =>
          cases y with
          | inl y => cases he
          | inr y => exact h)
  simpa using chi_le_of_coloring (extensionGraph J N) D

/-- Conversely, if every optimal old coloring blocks a new vertex then
the stable extension costs exactly one extra color. -/
theorem extension_chi_eq_of_blocking (J : SimpleGraph V) [Finite V] [Finite A]
    (N : A → Set V)
    (h : ∀ C : J.Coloring (Fin (chi J)), ∃ a : A, Blocked C N a) :
    chi (extensionGraph J N) = chi J + 1 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite A
  have hup := extension_chi_le J N
  by_contra hne
  have hle : chi (extensionGraph J N) ≤ chi J := by omega
  obtain ⟨D⟩ := (chi_le_iff_colorable (extensionGraph J N) (chi J)).mp hle
  let C : J.Coloring (Fin (chi J)) :=
    SimpleGraph.Coloring.mk (fun x => D (Sum.inl x)) (fun hadj => D.valid hadj)
  obtain ⟨a, ha⟩ := h C
  obtain ⟨z, hz, he⟩ := ha (D (Sum.inr a))
  exact D.valid (show (extensionGraph J N).Adj (Sum.inl z) (Sum.inr a) from hz) he

/-- The two parts of a bit partition (Bool has exactly two values). -/
def bitNeighborhood (β : V → Bool) (i : Bool) : Set V := {x | β x = i}

/-- Bit property as in Definition 2.3: each part is nonempty; every optimum
has a bit part meeting all classes; deleting a vertex of a part permits an
entire nonempty class still in that part. -/
def BitProperty (P : SimpleGraph V) (β : V → Bool) : Prop :=
  VertexCritical P ∧ (∀ i : Bool, (bitNeighborhood β i).Nonempty) ∧
  (∀ C : P.Coloring (Fin (chi P)), ∃ i : Bool, Blocked C (bitNeighborhood β) i) ∧
  ∀ (i : Bool) (z : V), β z = i →
    ∃ C : (deleteVertices P {z}).Coloring (Fin (chi (deleteVertices P {z}))),
      ServedAfterDeletion C (bitNeighborhood β i)

/-- Two stable vertices seeing respectively the two bit parts form an extension
of P. A deleted new vertex frees its opposite to use the class contained in
the deleted old vertex's bit part. -/
theorem bitProperty_extension (P : SimpleGraph V) [Finite V]
    (β : V → Bool) (h : BitProperty P β) :
    IsExtension P (bitNeighborhood β) := by
  classical
  let _ := Fintype.ofFinite V
  have hextra := extension_chi_eq_of_blocking P (bitNeighborhood β) h.2.2.1
  refine ⟨inferInstance, h.2.1, h.1, hextra, ?_⟩
  intro a z haz
  have hz : β z = a := haz
  obtain ⟨C, v, hv⟩ := h.2.2.2 a z hz
  have ht : chi (deleteVertices P {z}) + 2 = chi (extensionGraph P (bitNeighborhood β)) := by
    rw [hextra]
    have hcrit := h.1.2 z
    omega
  apply endpoint_critical_of_colorable (extensionGraph P (bitNeighborhood β)) ht.symm
  let col : ({(Sum.inr a : V ⊕ Bool), Sum.inl z}ᶜ : Set (V ⊕ Bool)) →
      Fin (chi (deleteVertices P {z})) :=
    fun x => match x with
      | ⟨Sum.inl w, hw⟩ => C ⟨w, by
          have hwz : w ≠ z := fun he => hw (by simp [he])
          simpa using hwz⟩
      | ⟨Sum.inr _, _⟩ => C v
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ hadj he
  · have hxz : x ≠ z := fun e => hx (by simp [e])
    have hyz : y ≠ z := fun e => hy (by simp [e])
    exact C.valid (v:=⟨x,by simpa using hxz⟩) (w:=⟨y,by simpa using hyz⟩) hadj he
  · have hyne : y ≠ a := fun e => hy (by simp [e])
    have hxz : x ≠ z := fun e => hx (by simp [e])
    have hc : C ⟨x, by simpa using hxz⟩ = C v := he
    have hpart : β x = a := hv _ hc
    have hedge : β x = y := hadj
    exact hyne (hedge.symm.trans hpart)
  · have hxne : x ≠ a := fun e => hx (by simp [e])
    have hyz : y ≠ z := fun e => hy (by simp [e])
    have hc : C ⟨y, by simpa using hyz⟩ = C v := he.symm
    have hpart : β y = a := hv _ hc
    have hedge : β y = x := hadj
    exact hxne (hedge.symm.trans hpart)
  · exact hadj

end DoubleCritical
