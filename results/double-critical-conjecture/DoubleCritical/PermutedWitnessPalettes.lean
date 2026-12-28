module

public import DoubleCritical.GlobalPaletteAllocation
public import DoubleCritical.PaletteBinPacking

/-! # Independent palette permutations and deterministic witnesses.
For each phase and incidence-plane copy, allow an arbitrary permutation
of all s=9p individual names. Every incidence edge remains in a single copy,
so palette disjointness survives. The witness of a given name in every
assigned block is then determined by the ordinary-vertex bijection. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)

noncomputable def levelIndex (d : ℕ) : TernaryLevel d ≃ Fin (6*d+3) :=
    Fintype.equivOfCardEq (by rw [phase_count_per_root,Fintype.card_fin])

noncomputable def indexedPhase (π : Phases (Block E m) d) : AllocatedPhase E m (6*d+3) :=
    (π.1,levelIndex d π.2)

omit [Field E] [Fintype E] [DecidableEq E] in
theorem indexedPhase_injective :
    Function.Injective (indexedPhase (E:=E) (m:=m) (d:=d)) := by
  intro π ρ he
  have hb := congrArg (fun v : AllocatedPhase E m (6*d+3) => v.1) he
  have hl := congrArg (fun v : AllocatedPhase E m (6*d+3) => v.2) he
  change π.1=ρ.1 at hb
  change levelIndex d π.2=levelIndex d ρ.2 at hl
  exact Prod.ext hb ((levelIndex d).injective hl)

variable (σ : Phases (Block E m) d→Fin m→Equiv.Perm (BinName (3^(d-1))))

/-- Apply the full-name permutation to the original palette, not merely
permute the nine groups. This is the uniform experiment of §6.3. -/
noncomputable def initialPalette (π : Phases (Block E m) d) (b : Block E m) :
    Finset (BinName (3^(d-1))) :=
    paletteNames (3^(d-1)) ((globalPalette hc hroom (indexedPhase π)).groups b)

noncomputable def permutedPalettes (π : Phases (Block E m) d) (b : Block E m) :
    Finset (BinName (3^(d-1))) :=
    (initialPalette hc hroom π b).map (σ π b.1).toEmbedding

theorem permuted_palette_card (π : Phases (Block E m) d) (b : Block E m) :
    (permutedPalettes hc hroom σ π b).card=if b=π.1 then
      2*3^(d-1) else 3*3^(d-1) := by
  classical
  unfold permutedPalettes initialPalette
  rw [Finset.card_map,palette_names_card]
  by_cases hb:b=π.1
  · rw [ite_eq_left hb,hb,show π.1=(indexedPhase π).1 from rfl,
      (globalPalette hc hroom (indexedPhase π)).root_exact,root_palette_card]
  · rw [ite_eq_right hb,(globalPalette hc hroom (indexedPhase π)).ordinary_card b hb]

noncomputable def witnessGroup (π : Phases (Block E m) d) (n : BinName (3^(d-1))) : Fin 3 :=
    Classical.choose (ExistsUnique.exists (assigned_palette_partition ((σ π π.1.1).symm n).1))

omit [Field E] [Fintype E] [DecidableEq E] in
theorem witnessGroup_mem (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    ((σ π π.1.1).symm n).1∈assignedPalette (witnessGroup σ π n) :=
    Classical.choose_spec (ExistsUnique.exists (assigned_palette_partition ((σ π π.1.1).symm n).1))

noncomputable def witnessBlock (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) : Block E m :=
    phaseAllocation hc hroom (indexedPhase π) (witnessGroup σ π n,j)

theorem witness_block_edge (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    blockEdge π.1 (witnessBlock hc hroom σ π n j) :=
    phase_allocation_edge hc hroom (indexedPhase π) (witnessGroup σ π n,j)

theorem witness_block_injective (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    Function.Injective (witnessBlock hc hroom σ π n) := by
  intro i j he
  exact congrArg Prod.snd ((phaseAllocation hc hroom (indexedPhase π)).injective he)

theorem witness_block_ne_root (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    witnessBlock hc hroom σ π n j≠π.1 :=
  fun he=>block_edge_cross _ _ (witness_block_edge hc hroom σ π n j) (congrArg blockSide he.symm)

theorem witness_name_in_palette (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    n∈permutedPalettes hc hroom σ π (witnessBlock hc hroom σ π n j) := by
  classical
  have hcopy : π.1.1=(witnessBlock hc hroom σ π n j).1 :=
    (witness_block_edge hc hroom σ π n j).1
  rw [permutedPalettes,Finset.mem_map_equiv,← hcopy]
  unfold initialPalette paletteNames
  apply Finset.mem_product.mpr
  refine ⟨?_,Finset.mem_univ _⟩
  change ((σ π π.1.1).symm n).1∈(globalPalette hc hroom (indexedPhase π)).groups
    (phaseAllocation hc hroom (indexedPhase π) (witnessGroup σ π n,j))
  rw [(globalPalette hc hroom (indexedPhase π)).assigned_exact]
  exact witnessGroup_mem σ π n

theorem witness_other_phase_palette (π ρ : Phases (Block E m) d) (hne : π≠ρ)
    (n : BinName (3^(d-1))) (j : Fin q) :
    Disjoint (permutedPalettes hc hroom σ ρ π.1)
      (permutedPalettes hc hroom σ ρ (witnessBlock hc hroom σ π n j)) := by
  classical
  have hcopy := (witness_block_edge hc hroom σ π n j).1
  unfold permutedPalettes
  simp only [← hcopy]
  apply (Finset.disjoint_map _).mpr
  have hd := witness_edge_other_phase_disjoint hc hroom (indexedPhase π) (indexedPhase ρ)
    (fun he=>hne (indexedPhase_injective he)) (witnessGroup σ π n,j)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1

end DoubleCritical.SpecialForms
