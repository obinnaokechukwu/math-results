module

public import DoubleCritical.TypeWitnesses

/-! V2 root-side type certificate. This leaves the stronger V1 Types record
and its theorems unchanged. The optimum proof requires one witness of the
root type per bin; type sizes are supplied independently. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

structure RootTypes where
  blockType : K → Bool
  witnessRoot : ∀ π b, ∃ x∈H.witness π b, blockType (D.block x)=blockType (D.root π)
  eachVertexSpecial : ∀ x : V, ∃ π, x∈D.special π
  specialAtLeastTwo : 2≤p
  typeVerticesAtLeast : ∀ i : Bool, 2*s≤((Finset.univ : Finset V).filter
    (fun x => blockType (D.block x)=i)).card

variable (T : D.RootTypes H) {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] in
theorem root_types_meet_every_color (hs : s=9*p) (hk : k=p+s) :
    ∃ i : Bool, ∀ c : Fin k, ∃ x : V, T.blockType (D.block x)=i ∧ C ⟨x,by simp⟩=c := by
  classical
  obtain ⟨π,hm,hsp,hrep,_⟩ := D.optimal_phase_no_spare H C hs hk
  refine ⟨T.blockType (D.root π),?_⟩
  intro c
  by_cases hc : c∈D.representedColors C H π
  · obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
    have hphase : (D.assignBin C H a).1=π := (Finset.mem_filter.mp ha).2
    let b := (D.assignBin C H a).2
    obtain ⟨x,hxw,hxt⟩ := T.witnessRoot π b
    obtain ⟨a',ha',hea'⟩ := D.witness_uses_own_bin H C π hsp b hxw
    obtain ⟨u,hu,huniq⟩ := D.unique_color_assigned_bin H C π hm hrep b
    have hea : D.assignBin C H a=(π,b) := Prod.ext hphase rfl
    have hsame : a'=a := (huniq a' hea').trans (huniq a hea).symm
    exact ⟨x,hxt,ha'.symm.trans ((congrArg Subtype.val hsame).trans hac)⟩
  · obtain ⟨a,ha⟩ := D.every_nonbin_color_has_special H C π hsp c hc
    have hroot : D.block a.val=D.root π := D.specialRoot π a.val (Finset.mem_sdiff.mp a.property).1
    exact ⟨a.val,congrArg T.blockType hroot,ha⟩

omit [Fintype P] [DecidableEq B] in
theorem another_special_root_type (z : V) :
    ∃ π w, z∈D.special π ∧ w∈D.special π ∧ z≠w ∧
      T.blockType (D.block z)=T.blockType (D.block w) := by
  obtain ⟨π,hz⟩ := T.eachVertexSpecial z
  classical
  have hp : 2≤(D.special π).card := by rw [H.specialCard]; exact T.specialAtLeastTwo
  have hc : 0<((D.special π).erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hc
  have hw' := Finset.mem_erase.mp hw
  exact ⟨π,w,hz,hw'.2,Ne.symm hw'.1,congrArg T.blockType
    ((D.specialRoot π z hz).trans (D.specialRoot π w hw'.2).symm)⟩

end DoubleCritical.PhaseData
