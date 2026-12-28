module

public import DoubleCritical.PermutedWitnessPalettes

/-! # Actual witnesses in bins, with deterministic adjacency (§6.2).
For any per-copy palette permutation and any legal ordinary bijections,
each witness list has q vertices on distinct assigned blocks. Each is
adjacent to every special vertex of its own phase by the actual PhaseData
graph definition. The independent random block bits and five bad-event
bounds remain separate obligations in §6.3–6.6. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (σ : Phases (Block E m) d→Fin m→Equiv.Perm (BinName (3^(d-1))))
variable (e : Bijections A (permutedPalettes hc hroom σ))

noncomputable def witnessVertex (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    Vertices (Block E m) d :=
    namedVertex A (permutedPalettes hc hroom σ) e π (witnessBlock hc hroom σ π n j) n
      (witness_name_in_palette hc hroom σ π n j)

theorem witness_vertex_block (π : Phases (Block E m) d) (n : BinName (3^(d-1))) (j : Fin q) :
    (witnessVertex hc hroom A σ e π n j).1=witnessBlock hc hroom σ π n j := rfl

theorem witness_vertex_injective_block (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    Function.Injective (fun j => (witnessVertex hc hroom A σ e π n j).1) :=
    witness_block_injective hc hroom σ π n

noncomputable def witnessList (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    Finset (Vertices (Block E m) d) := by
  classical
  exact Finset.univ.image (witnessVertex hc hroom A σ e π n)

theorem witness_list_card (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    (witnessList hc hroom A σ e π n).card=q := by
  classical
  rw [witnessList,Finset.card_image_of_injective _ (fun i j he=>
      witness_vertex_injective_block hc hroom A σ e π n (congrArg Prod.fst he)),Finset.card_univ,Fintype.card_fin]

theorem witness_list_subset_bin (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    witnessList hc hroom A σ e π n⊆packedBin A (permutedPalettes hc hroom σ) e π n := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  exact namedVertex_in_bin A (permutedPalettes hc hroom σ) e π _ n _

variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

noncomputable def witnessPhaseData :
    PhaseData (Vertices (Block E m) d) (Phases (Block E m) d) (BinName (3^(d-1))) (Block E m) :=
    A.toPhaseData G hclique (packedBijections A (permutedPalettes hc hroom σ) e)

theorem witness_adjacency (π : Phases (Block E m) d) (n : BinName (3^(d-1)))
    {v w : Vertices (Block E m) d} (hv : v∈witnessList hc hroom A σ e π n) (hw : w∈A.special π) :
    (witnessPhaseData hc hroom A σ e G hclique).graph.Adj v w := by
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  have hroot := A.special_root π hw
  have hblock : (witnessVertex hc hroom A σ e π n j).1≠w.1 := by
    rw [witness_vertex_block,hroot]
    exact witness_block_ne_root hc hroom σ π n j
  have hne : witnessVertex hc hroom A σ e π n j≠w := fun he=>hblock (congrArg Prod.fst he)
  have hm : ¬(witnessVertex hc hroom A σ e π n j∈A.globalMarks ∧ w∈A.globalMarks) :=
    fun he=>hblock (A.global_marks_same_block he.1 he.2)
  apply ((witnessPhaseData hc hroom A σ e G hclique).adj_unmarked_pair_iff hm).mpr
  refine ⟨hne,?_⟩
  intro ρ b hbin
  by_cases he : ρ=π
  · subst ρ
    exact packed_bin_ordinary A (permutedPalettes hc hroom σ) e hbin.2 hw
  · have hd : Disjoint (permutedPalettes hc hroom σ ρ (witnessVertex hc hroom A σ e π n j).1)
        (permutedPalettes hc hroom σ ρ w.1) := by
      rw [witness_vertex_block,hroot]
      exact (witness_other_phase_palette hc hroom σ π ρ (fun h => he h.symm) n j).symm
    exact palette_disjoint_no_common_bin A (permutedPalettes hc hroom σ) e ρ hd b hbin

/-- The actual witness-block map can be supplied to the independent fair-bit
bad-event bound without any assumptions on palettes or bijections. -/
theorem witness_list_block_card (π : Phases (Block E m) d) (n : BinName (3^(d-1))) :
    ((witnessList hc hroom A σ e π n).image Prod.fst).card=q := by
  classical
  have hi : Function.Injective (Prod.fst ∘ witnessVertex hc hroom A σ e π n) :=
    witness_vertex_injective_block hc hroom A σ e π n
  rw [witnessList,Finset.image_image,Finset.card_image_of_injective _ hi,
    Finset.card_univ,Fintype.card_fin]

end DoubleCritical.SpecialForms
