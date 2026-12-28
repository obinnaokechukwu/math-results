module

public import DoubleCritical.WitnessAllocation
public import DoubleCritical.PhasePalettes
public import Mathlib.Data.Fintype.Sum

/-! # Global incidence copies, unique witness reservations, and palettes.
Each block is a point or line in one of M disjoint affine planes; each
phase uses 3q distinct outgoing neighbor blocks. The same incidence
edge cannot be assigned to two phases, even at opposite endpoints. -/

@[expose] public section

namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
abbrev Block (E : Type u) (m : ℕ) := Fin m × (Point E ⊕ Line E)

def blockSide {m : ℕ} (x : Block E m) : Bool :=
  match x.2 with | Sum.inl _=>false | Sum.inr _=>true

def blockEdge {m : ℕ} (x y : Block E m) : Prop :=
  x.1=y.1 ∧ match x.2,y.2 with
    | Sum.inl p,Sum.inr l=>Incident p l
    | Sum.inr l,Sum.inl p=>Incident p l
    | _,_=>False

omit [Field E] [DecidableEq E] in
theorem block_card (m : ℕ) :
    Fintype.card (Block E m)=m*(2*Fintype.card E^2) := by
  change Fintype.card (Fin m × ((E × E) ⊕ (E × E))) = _
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,pow_two,two_mul]

omit [Fintype E] [DecidableEq E] in
theorem block_edge_symm {m : ℕ} (x y : Block E m) (h : blockEdge x y) :
    blockEdge y x := by
  rcases x with ⟨i,p|l⟩ <;> rcases y with ⟨j,q|k⟩ <;>
    simp [blockEdge] at h ⊢ <;> exact ⟨h.1.symm,h.2⟩

omit [Fintype E] [DecidableEq E] in
theorem block_edge_cross {m : ℕ} (x y : Block E m) (h : blockEdge x y) :
    blockSide x≠blockSide y := by
  rcases x with ⟨i,p|l⟩ <;> rcases y with ⟨j,q|k⟩ <;>
    simp [blockEdge,blockSide] at h ⊢

omit [Fintype E] [DecidableEq E] in
theorem block_common_unique {m : ℕ} (root x y z : Block E m)
    (hxr : x≠root) (hry : blockEdge root y) (hxy : blockEdge x y)
    (hrz : blockEdge root z) (hxz : blockEdge x z) : y=z := by
  rcases root with ⟨i,p|l⟩ <;> rcases x with ⟨j,q|k⟩ <;>
    rcases y with ⟨a,r|n⟩ <;> rcases z with ⟨b,s|t⟩ <;>
    simp [blockEdge] at hry hxy hrz hxz
  · have hpq : p≠q := fun he=>hxr (Prod.ext (hxy.1.trans hry.1.symm) (congrArg Sum.inl he.symm))
    exact Prod.ext (hry.1.symm.trans hrz.1) (congrArg Sum.inr (common_line_unique hpq hry.2 hxy.2 hrz.2 hxz.2))
  · have hlk : l≠k := fun he=>hxr (Prod.ext (hxy.1.trans hry.1.symm) (congrArg Sum.inr he.symm))
    exact Prod.ext (hry.1.symm.trans hrz.1) (congrArg Sum.inl (common_point_unique hlk hry.2 hrz.2 hxy.2 hxz.2))

variable {m f q half : ℕ} (hc : Fintype.card E=2*half) (hroom : f*3*q≤half)

noncomputable def blockAllocation (root : Block E m) : Slot f q ↪ Block E m :=
  match root with
  | (i,Sum.inl p) => ⟨fun t=>(i,Sum.inr (pointAllocation half f q hc hroom p t).val),
      fun _a _b he => pointAllocation_injective_block half f q hc hroom p (Sum.inr.inj (congrArg Prod.snd he))⟩
  | (i,Sum.inr l) => ⟨fun t=>(i,Sum.inl (lineAllocation half f q hc hroom l t).val),
      fun _a _b he => lineAllocation_injective_block half f q hc hroom l (Sum.inl.inj (congrArg Prod.snd he))⟩

theorem block_allocation_edge (root : Block E m) (s : Slot f q) :
    blockEdge root (blockAllocation hc hroom root s) := by
  rcases root with ⟨i,p|l⟩
  · exact ⟨rfl,(pointAllocation half f q hc hroom p s).property.1⟩
  · exact ⟨rfl,(lineAllocation half f q hc hroom l s).property.1⟩

theorem block_no_double_allocation (root x : Block E m) (s t : Slot f q) :
    ¬(blockAllocation hc hroom root s=x ∧ blockAllocation hc hroom x t=root) := by
  rcases root with ⟨i,p|l⟩ <;> rcases x with ⟨j,a|b⟩ <;>
    intro h
  · cases congrArg Prod.snd h.1
  · exact no_double_allocation half f q hc hroom p b s t
      ⟨Sum.inr.inj (congrArg Prod.snd h.1),Sum.inl.inj (congrArg Prod.snd h.2)⟩
  · exact no_double_allocation half f q hc hroom a l t s
      ⟨Sum.inr.inj (congrArg Prod.snd h.2),Sum.inl.inj (congrArg Prod.snd h.1)⟩
  · cases congrArg Prod.snd h.1

abbrev AllocatedPhase (E : Type u) (m f : ℕ) := Block E m × Fin f

noncomputable def phaseAllocation (π : AllocatedPhase E m f) : Fin 3×Fin q ↪ Block E m :=
    ⟨fun t=>blockAllocation hc hroom π.1 (π.2,t.1,t.2),fun _a _b he=>
      congrArg Prod.snd ((blockAllocation hc hroom π.1).injective he)⟩

theorem phase_allocation_edge (π : AllocatedPhase E m f) (t : Fin 3×Fin q) :
    blockEdge π.1 (phaseAllocation hc hroom π t) :=
    block_allocation_edge hc hroom π.1 (π.2,t.1,t.2)

theorem phase_same_root_distinct (π ρ : AllocatedPhase E m f) (hroot : π.1=ρ.1)
    (hne : π≠ρ) (s t : Fin 3×Fin q) :
    phaseAllocation hc hroom π s≠phaseAllocation hc hroom ρ t := by
  rcases π with ⟨x,i⟩
  rcases ρ with ⟨y,j⟩
  change x=y at hroot
  subst y
  intro he
  have ht := (blockAllocation hc hroom x).injective he
  exact hne (Prod.ext rfl (congrArg Prod.fst ht))

theorem phase_opposite_root_excluded (π ρ : AllocatedPhase E m f) (s t : Fin 3×Fin q) :
    ¬(phaseAllocation hc hroom π s=ρ.1 ∧ phaseAllocation hc hroom ρ t=π.1) :=
    block_no_double_allocation hc hroom π.1 ρ.1 (π.2,s.1,s.2) (ρ.2,t.1,t.2)

noncomputable def globalPalette (π : AllocatedPhase E m f) :
    PaletteCertificate blockSide blockEdge π.1 (phaseAllocation hc hroom π) :=
  Classical.choice (phase_palette_exists blockSide blockEdge π.1 (phaseAllocation hc hroom π)
    block_edge_symm block_edge_cross (block_common_unique π.1) (phase_allocation_edge hc hroom π))

/-- An incidence edge reserved to a phase is palette-disjoint in every
other phase, including phases rooted at its opposite endpoint. -/
theorem witness_edge_other_phase_disjoint (π ρ : AllocatedPhase E m f) (hne : π≠ρ)
    (s : Fin 3×Fin q) :
    Disjoint ((globalPalette hc hroom ρ).groups π.1)
      ((globalPalette hc hroom ρ).groups (phaseAllocation hc hroom π s)) := by
  apply (globalPalette hc hroom ρ).disjoint_except_assigned π.1 _ (phase_allocation_edge hc hroom π s)
  rintro (⟨hroot,t,he⟩|⟨hop,t,he⟩)
  · exact phase_same_root_distinct hc hroom π ρ hroot hne s t he.symm
  · exact phase_opposite_root_excluded hc hroom π ρ s t ⟨hop,he⟩

end DoubleCritical.IncidencePlane
