module

public import DoubleCritical.PrivateCover.AffineBlocking
public import DoubleCritical.PrivateCover.LiftedBoxes

/-!
# All codimension-two direction spaces and the common enumerated list

Every binary subspace of codimension at most two is the intersection of
two functional kernels, with zero equations when needed. Use actual
separating functionals and finite-dimensional strictness; no narrower
class of subspaces is assumed. Thus the preceding blocking set spans
every D-intersection required by Lemma 3.1. The direction index is
precisely the subtype of the one common finite set D.erase 0.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem subspace_two_kernels (W : Submodule (ZMod 2) V)
    (hcodim : Module.finrank (ZMod 2) V≤Module.finrank (ZMod 2) W+2) :
    ∃ ψ χ : V→ₗ[ZMod 2] ZMod 2,W=LinearMap.ker (ψ.prod χ) := by
  classical
  by_cases htop : W=⊤
  · refine ⟨0,0,?_⟩
    rw [LinearMap.ker_prod,LinearMap.ker_zero,inf_top_eq,htop]
  · obtain ⟨ψ,hψ,hWψ⟩ := Submodule.exists_le_ker_of_lt_top W
        (lt_of_le_of_ne le_top htop)
    let K₁ := LinearMap.ker ψ
    have hK₁ : K₁<⊤ := lt_of_le_of_ne le_top
      (fun h => hψ (LinearMap.ker_eq_top.mp h))
    by_cases hW : W=K₁
    · exact ⟨ψ,0,by rw [LinearMap.ker_prod,LinearMap.ker_zero,inf_top_eq]; exact hW⟩
    · have hlt : W<K₁ := lt_of_le_of_ne hWψ hW
      obtain ⟨x,hx,hxW⟩ := exists_mem_notMem_of_lt hlt
      obtain ⟨χ,hχx,hWχ⟩ := Submodule.exists_le_ker_of_notMem hxW
      let K₂ := LinearMap.ker (ψ.prod χ)
      have hWK₂ : W≤K₂ := by
        change W≤LinearMap.ker (ψ.prod χ)
        rw [LinearMap.ker_prod]
        exact le_inf hWψ hWχ
      have hK₂K₁ : K₂≤K₁ := by
        change LinearMap.ker (ψ.prod χ)≤LinearMap.ker ψ
        rw [LinearMap.ker_prod]
        exact inf_le_left
      have hxK₂ : x∉K₂ := by
        intro h
        change x∈LinearMap.ker (ψ.prod χ) at h
        rw [LinearMap.ker_prod] at h
        exact hχx (LinearMap.mem_ker.mp h.2)
      have hK₂lt : K₂<K₁ :=
        lt_of_le_of_ne hK₂K₁ (fun h => hxK₂ (h.symm ▸ hx))
      have hdim₂ := Submodule.finrank_lt_finrank_of_lt hK₂lt
      have hdim₁ := Submodule.finrank_lt_finrank_of_lt hK₁
      rw [finrank_top (ZMod 2) V] at hdim₁
      have hd : Module.finrank (ZMod 2) K₂≤Module.finrank (ZMod 2) W := by omega
      exact ⟨ψ,χ,Submodule.eq_of_le_of_finrank_le hWK₂ hd⟩

/-- Exact all-codimension-two span property of the actual blocking set. -/
theorem blocking_span_codim_two (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t)
    (W : Submodule (ZMod 2) V)
    (hcodim : Module.finrank (ZMod 2) V≤Module.finrank (ZMod 2) W+2) :
    Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}=⊤ := by
  obtain ⟨ψ,χ,rfl⟩ := subspace_two_kernels W hcodim
  exact blocking_span_two_kernel D hD ψ χ

/-- The index of the common direction list, exactly D with zero removed. -/
abbrev DirectionIndex (D : Finset V) := ↥(D.erase 0)

/-- No other ambient vectors occur as direction indices. -/
def directionVector (D : Finset V) : DirectionIndex D→V := Subtype.val

omit [FiniteDimensional (ZMod 2) V] [Fintype V] in
/-- Transfer a span on the subspace subtype into the ambient free list.
Directions outside W are replaced by zeros only for this algebraic
calculation; their bits remain fixed in the actual masks. -/
theorem freeDirections_span_from_intersection (D : Finset V)
    (W : Submodule (ZMod 2) V)
    (h : Submodule.span (ZMod 2) {x:W | x.val∈D.erase 0}=⊤) :
    Submodule.span (ZMod 2) (Set.range (freeDirections (directionVector D) W))=W := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val∈W <;> simp [freeDirections,directionVector,hi,W.zero_mem]
  · have hmap := congrArg (Submodule.map W.subtype) h
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype] at hmap
    refine le_trans hmap.ge ?_
    apply Submodule.span_mono
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x.val,hx⟩,?_⟩
    change (if x.val ∈ W then x.val else 0) = x.val
    exact ite_eq_left x.property

theorem freeDirections_span_codim_two (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t)
    (W : Submodule (ZMod 2) V)
    (hcodim : Module.finrank (ZMod 2) V≤Module.finrank (ZMod 2) W+2) :
    Submodule.span (ZMod 2) (Set.range (freeDirections (directionVector D) W))=W :=
  freeDirections_span_from_intersection D W (blocking_span_codim_two D hD W hcodim)

/-- In particular, the common D.erase 0 list itself spans the entire
ambient space. -/
theorem directions_span_top (D : Finset V)
    (hD : ∀ t : TripleEquation V,(solutions t).Nonempty →
      ∃ v∈D,v∈solutions t) :
    Submodule.span (ZMod 2) (Set.range (directionVector D))=⊤ := by
  have h := freeDirections_span_codim_two D hD ⊤ (by rw [finrank_top (ZMod 2) V]; omega)
  have he : freeDirections (directionVector D) ⊤=directionVector D := by
    classical funext i; simp [freeDirections]
  rwa [he] at h

omit [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] [Fintype V] in
theorem direction_index_bit_bound (D : Finset V) (j : ℕ)
    (hD : D.card≤48*j) :
    2*Fintype.card (DirectionIndex D)≤96*j := by
  rw [Fintype.card_coe]
  have h := Finset.card_le_card (Finset.erase_subset 0 D)
  omega

end DoubleCritical.PrivateCover
