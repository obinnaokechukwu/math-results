module

public import DoubleCritical.GlobalPaletteAllocation
public import DoubleCritical.PaletteBinPacking

/-! # Deterministic selected-name fibers for coverage.
The original list of phase/name pairs I is partitioned into its phase fibers. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d : ℕ}
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "J" => P×Fin m
-- The list and dimension bound are explicit binders below.

omit [Field E] [Fintype E] in
noncomputable def selectedNames (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (π : Phases (Block E m) d) : Finset (BinName (3^(d-1))) := by
  classical
  exact Finset.univ.filter (fun n : BinName (3^(d-1)) => (π,n)∈I)

omit [Field E] [Fintype E] [DecidableEq E] in
theorem selected_name_mem (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (π : P) (n : B) : n∈selectedNames I π ↔ (π,n)∈I := by
  classical
  simp [selectedNames]

omit [Field E] [Fintype E] in
theorem selected_names_card (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (π : P) :
    (selectedNames I π).card=(I.filter (fun i=>i.1=π)).card := by
  classical
  let e : B ↪ P×B := ⟨fun n=>(π,n),fun _ _ he=>congrArg (fun v : P×B => v.2) he⟩
  have he : (selectedNames I π).map e=I.filter (fun i=>i.1=π) := by
    ext i
    constructor
    · intro hi
      obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨(selected_name_mem I π n).mp hn,rfl⟩
    · intro hi
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_map.mpr ⟨i.2,(selected_name_mem I π i.2).mpr (by rwa [←he]),Prod.ext he.symm rfl⟩
  rw [←he,Finset.card_map]

omit [Field E] in
theorem selected_name_sum (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : (∑ π : P,(selectedNames I π).card)=I.card := by
  classical
  simp_rw [selected_names_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter I (Finset.univ : Finset P) (fun i : P×B => i.1)]
  simp

omit [Field E] [Fintype E] in
noncomputable abbrev selectedFamily (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (j : J) : Finset B := selectedNames I j.1

end DoubleCritical.SpecialForms
