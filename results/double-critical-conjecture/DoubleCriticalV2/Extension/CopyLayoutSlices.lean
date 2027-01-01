module

public import DoubleCriticalV2.Extension.LayoutNeighborhood
public import DoubleCriticalV2.Extension.SigmaCopyJoinTransport
public import DoubleCritical.AddedDegreeAndMinorBounds

/-! The actual direct one-cube neighborhoods see at least one complete
bit part in every non-target factor. Use the same added occurrences and
the canonical sigma-to-copy transport, not a new neighborhood model. -/

namespace DoubleCritical.V2.TargetLayout

open ProductIsolation

universe u v w z
variable {n : ℕ} {V : Type w} {T : Type z}
variable {J : T→Type u} {L : T→Type v} {B : ∀ t,J t→Finset (L t)}
variable (F : SimpleGraph V) (factor : T→Fin n)
variable (D : TargetLayout B (targetBits (Function.Embedding.refl (Fin n)) factor))
variable (Q : ∀ t,L t→Set V) (β : V→Bool)

/-- Each non-target factor sees one entire compatible bit part, even
when the box leaves its coordinate free. -/
public theorem same_copy_neighbor_slice_lower [Fintype V] (c : ℕ)
    (_hβ : ∀ b : Bool,c≤((Finset.univ : Finset V).filter (fun x => β x=b)).card)
    (a : D.Occurrence) (i : Fin n)
    (_hn : ∀ q : (Σ _ : Fin n,Set V),D.directTarget (Function.Embedding.refl (Fin n)) factor Q a=some q → q.1≠i) :
    c≤(addedNeighborSlice (transportNeighborhood (sigmaCopyJoinIso (I:=Fin n) F)
          (D.neighborhood (Function.Embedding.refl (Fin n)) factor Q (fun _ => β))) a i).card := by
  classical
  obtain ⟨b,hbox⟩ : ∃ b : Bool,D.box a i=none ∨ D.box a i=some b := by
    cases D.box a i with
    | none => exact ⟨false,Or.inl rfl⟩
    | some b => exact ⟨b,Or.inr rfl⟩
  have hsub : ((Finset.univ : Finset V).filter (fun x => β x=b)) ⊆
      addedNeighborSlice (transportNeighborhood (sigmaCopyJoinIso (I:=Fin n) F)
        (D.neighborhood (Function.Embedding.refl (Fin n)) factor Q (fun _ => β))) a i := by
    intro x hx
    have hb : β x=b := (Finset.mem_filter.mp hx).2
    have hb' : D.box a i=none ∨ D.box a i=some (β x) :=
      Eq.mpr (congrArg (fun b : Bool => D.box a i=none ∨ D.box a i=some b) hb) hbox
    have hmem : (⟨i,x⟩ : Σ _ : Fin n,V)∈D.neighborhood
        (Function.Embedding.refl (Fin n)) factor Q (fun _ => β) a := by
      exact (direct_nontarget_bit_mem_iff (V:=fun _ : Fin n => V)
        (Function.Embedding.refl (Fin n)) (fun _ => β) D.box
        (D.directTarget (V:=fun _ : Fin n => V) (Function.Embedding.refl (Fin n)) factor Q)
        a i _hn x).mpr hb'
    have hpair : (i,x)∈transportNeighborhood (sigmaCopyJoinIso (I:=Fin n) F)
        (D.neighborhood (Function.Embedding.refl (Fin n)) factor Q (fun _ => β)) a :=
      (transportNeighborhood_mem (sigmaCopyJoinIso (I:=Fin n) F)
        (D.neighborhood (Function.Embedding.refl (Fin n)) factor Q (fun _ => β)) a ⟨i,x⟩).mpr hmem
    unfold addedNeighborSlice
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpair⟩
  exact (_hβ b).trans (Finset.card_le_card hsub)

/-- Every actual occurrence has at most one exceptional factor. Choose
the target factor for a target occurrence, and any factor for a leftover
point (which in fact has no exceptional factor at all). -/
public theorem same_copy_neighbor_slices_except [Fintype V] (_hn : 0<n) (c : ℕ)
    (_hβ : ∀ b : Bool,c≤((Finset.univ : Finset V).filter (fun x => β x=b)).card)
    (a : D.Occurrence) :
    ∃ i : Fin n,∀ j : Fin n,j≠i → c≤(addedNeighborSlice (transportNeighborhood (sigmaCopyJoinIso (I:=Fin n) F)
          (D.neighborhood (Function.Embedding.refl (Fin n)) factor Q (fun _ => β))) a j).card :=
  match a with
  | Sum.inl a => ⟨factor a.1,fun j hne =>
      same_copy_neighbor_slice_lower F factor D Q β c _hβ (Sum.inl a) j
        (D.target_nonTarget (V:=fun _ : Fin n => V) (Function.Embedding.refl (Fin n)) factor Q a.2 j hne.symm)⟩
  | Sum.inr x => ⟨⟨0,_hn⟩,fun j _ =>
      same_copy_neighbor_slice_lower F factor D Q β c _hβ (Sum.inr x) j
        (D.leftover_nonTarget (V:=fun _ : Fin n => V) (Function.Embedding.refl (Fin n)) factor Q x j)⟩

end DoubleCritical.V2.TargetLayout
