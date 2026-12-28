module

public import DoubleCritical.JoinMinorAndDegree

/-! Join transport for the actual complete-minor branch certificate.
This conditional module depends on the future independently admitted
CliqueBranchModel, not on any sample or outer extension. -/

@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

theorem join_left_branch_connected (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset V) (hS : (G.induce (S : Set V)).Connected) :
    ((join G H).induce ((S.map (Function.Embedding.inl : V ↪ V ⊕ W)) : Set (V ⊕ W))).Connected := by
  let f : G.induce (S : Set V) →g
      (join G H).induce ((S.map (Function.Embedding.inl : V ↪ V ⊕ W)) : Set (V ⊕ W)) :=
    ⟨fun x => ⟨Sum.inl x.val, Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩,fun hx => hx⟩
  apply hS.map f
  intro y
  obtain ⟨x,hx,he⟩ := Finset.mem_map.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem join_right_branch_connected (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Finset W) (hS : (H.induce (S : Set W)).Connected) :
    ((join G H).induce ((S.map (Function.Embedding.inr : W ↪ V ⊕ W)) : Set (V ⊕ W))).Connected := by
  let f : H.induce (S : Set W) →g
      (join G H).induce ((S.map (Function.Embedding.inr : W ↪ V ⊕ W)) : Set (V ⊕ W)) :=
    ⟨fun x => ⟨Sum.inr x.val, Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩,fun hx => hx⟩
  apply hS.map f
  intro y
  obtain ⟨x,hx,he⟩ := Finset.mem_map.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

/-- Sum the actual disjoint connected branch sets, preserving all cross
edges by the defining adjacency of the join. -/
noncomputable def joinedBranchModel (G : SimpleGraph V) (H : SimpleGraph W)
    {a b : ℕ} (L : CliqueBranchModel G (Fin a)) (R : CliqueBranchModel H (Fin b)) :
    CliqueBranchModel (join G H) (Fin a ⊕ Fin b) where
  branch := fun
    | .inl i => (L.branch i).map Function.Embedding.inl
    | .inr j => (R.branch j).map Function.Embedding.inr
  connected := fun
    | .inl i => join_left_branch_connected G H (L.branch i) (L.connected i)
    | .inr j => join_right_branch_connected G H (R.branch j) (R.connected j)
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hz
        obtain ⟨y,hy,he'⟩ := Finset.mem_map.mp hz'
        have hxy : x=y := Sum.inl.inj (he.trans he'.symm)
        exact Finset.disjoint_left.mp (L.disjoint i j (fun h => hij (congrArg Sum.inl h))) hx (hxy.symm ▸ hy)
      | inr j =>
        obtain ⟨x,_,he⟩ := Finset.mem_map.mp hz
        obtain ⟨y,_,he'⟩ := Finset.mem_map.mp hz'
        have hfalse : (Sum.inl x : V ⊕ W) = Sum.inr y := he.trans he'.symm
        exact Sum.inl_ne_inr hfalse
    | inr i =>
      cases j with
      | inl j =>
        obtain ⟨x,_,he⟩ := Finset.mem_map.mp hz
        obtain ⟨y,_,he'⟩ := Finset.mem_map.mp hz'
        have hfalse : (Sum.inr x : V ⊕ W) = Sum.inl y := he.trans he'.symm
        exact Sum.inr_ne_inl hfalse
      | inr j =>
        obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hz
        obtain ⟨y,hy,he'⟩ := Finset.mem_map.mp hz'
        have hxy : x=y := Sum.inr.inj (he.trans he'.symm)
        exact Finset.disjoint_left.mp (R.disjoint i j (fun h => hij (congrArg Sum.inr h))) hx (hxy.symm ▸ hy)
  between := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨x,hx,y,hy,he⟩ := L.between i j (fun h => hij (congrArg Sum.inl h))
        exact ⟨Sum.inl x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,
          Sum.inl y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,he⟩
      | inr j =>
        obtain ⟨x⟩ := (L.connected i).nonempty
        obtain ⟨y⟩ := (R.connected j).nonempty
        exact ⟨Sum.inl x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩,
          Sum.inr y.val,Finset.mem_map.mpr ⟨y.val,y.property,rfl⟩,
          join_adj_cross G H x.val y.val⟩
    | inr i =>
      cases j with
      | inl j =>
        obtain ⟨x⟩ := (R.connected i).nonempty
        obtain ⟨y⟩ := (L.connected j).nonempty
        exact ⟨Sum.inr x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩,
          Sum.inl y.val,Finset.mem_map.mpr ⟨y.val,y.property,rfl⟩,
          join_adj_cross_rev G H y.val x.val⟩
      | inr j =>
        obtain ⟨x,hx,y,hy,he⟩ := R.between i j (fun h => hij (congrArg Sum.inr h))
        exact ⟨Sum.inr x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,
          Sum.inr y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,he⟩

theorem hasCliqueMinor_join (G : SimpleGraph V) (H : SimpleGraph W)
    {a b : ℕ} (hG : HasCliqueMinor G a) (hH : HasCliqueMinor H b) :
    HasCliqueMinor (join G H) (a+b) := by
  obtain ⟨L⟩ := hG
  obtain ⟨R⟩ := hH
  simpa only [Fintype.card_sum,Fintype.card_fin] using
    branch_model_reindex (join G H) (joinedBranchModel G H L R)

end DoubleCritical
