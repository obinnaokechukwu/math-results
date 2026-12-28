module

public import DoubleCritical.MarkedOuterLossCore
public import DoubleCritical.SimultaneousExtensionTheorem

/-! The exact target gain in every copy of the simultaneous extension
supplies all strict marked losses. The saturated marked cases are
handled by the stable-extension squeeze, not by an added hypothesis. -/

@[expose] public section
namespace DoubleCritical

open ProductIsolation

universe u v
variable {V : Type u} {M : Type v}

theorem simultaneous_removed_target_image {n : ℕ} {C : Type*} {D : C→Type*}
    (i : Fin n) (X : Set V) :
    (Cube.CellExtensions.removedAll (A:=D) (Cube.CellExtensions.targetDeletedSet i X) ∅ :
        Set ((Fin n×V)⊕(Σ c,D c))) =
      joinVertexSet (copyVertexMark i '' X) ∅ := by
  unfold Cube.CellExtensions.removedAll
  congr 1
  ext z
  rcases z with ⟨j,x⟩
  by_cases h : j=i
  · subst j
    simp [Cube.CellExtensions.removedOld,Cube.CellExtensions.targetDeletedSet,copyVertexMark,copyMark]
  · simp [Cube.CellExtensions.removedOld,Cube.CellExtensions.targetDeletedSet,copyVertexMark,copyMark,h,Ne.symm h]

theorem simultaneous_marked_min_profile {n : ℕ} {C Q : Type*}
    {Aline : C→Type*} [Fintype C] [DecidableEq C] [∀ c,Fintype (Aline c)]
    [Finite M] [Fintype V] {J : SimpleGraph V} {Nbit : Bool→Set V}
    (D : Cube.CellExtensions J Nbit n Aline)
    (G : SimpleGraph M) (i : Fin n) (e : M↪V) (r : Set M→ℕ)
    (h : MarkedProfile G J e r) (Xq : Q→Set V)
    (hcover : ∀ X : Set M,r X<chi (G.induce X) → ∃ q,Xq q=e '' X)
    (hextra : chi D.simultaneousGraph=chi (copyJoin (I:=Fin n) J)+1)
    (htarget : ∀ q,loss D.simultaneousGraph
      (Cube.CellExtensions.removedAll (Cube.CellExtensions.targetDeletedSet i (Xq q)) ∅)=
        loss J (Xq q)+1) :
    MarkedProfile G D.simultaneousGraph
      (extensionMark (A:=Σ c,Aline c) (copyMark i e))
      (fun X => min (r X+1) (chi (G.induce X))) := by
  classical
  apply extension_marked_min_profile G (copyJoin J) D.simultaneousNeighborhood
    (copyMark i e) r (copyJoin_marked_profile G J i e r h) hextra
  intro X hx
  obtain ⟨q,hq⟩ := hcover X hx
  have ht := htarget q
  rw [hq,simultaneous_removed_target_image] at ht
  rw [extensionMark_image,copyMark_image]
  exact ht.trans (by rw [h.2 X])

end DoubleCritical
