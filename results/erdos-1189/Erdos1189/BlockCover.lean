module
public import Erdos1189.DigitModel
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- On an outside escaping word, the covering rows inspecting a digit
supply distinct labels for every symbol at that digit. -/
theorem block_symbol_matching (p : ι → ℕ) (support : ρ → Finset ι)
    (i : ι) (S P : Finset ρ) (hS : ∀ r∈S, i ∉ support r)
    (hP : ∀ r∈P, i ∈ support r) (a : ρ → Word p)
    (ha : RowCovers support (S ∪ P) a) (w : Word p)
    (hw : ∀ r∈S, ¬ RowHits support a r w) :
    ∃ f : Fin (p i) → P, Function.Injective f ∧
      ∀ z, RowHits support a (f z).val (Function.update w i z) := by
  classical
  have h : ∀ z : Fin (p i), ∃ r : P, RowHits support a r.val (Function.update w i z) := by
    intro z
    obtain ⟨r,hr,hHit⟩ := ha (Function.update w i z)
    rcases Finset.mem_union.mp hr with hrS | hrP
    · exfalso
      apply hw r hrS
      intro j hj
      have hji : j ≠ i := fun e => hS r hrS (e ▸ hj)
      simpa only [Function.update_of_ne hji] using hHit j hj
    · exact ⟨⟨r,hrP⟩,hHit⟩
  choose f hf using h
  refine ⟨f,?_,hf⟩
  intro z z' he
  have h1 := hf z i (hP _ (f z).property)
  have h2 := hf z' i (hP _ (f z').property)
  simp only [Function.update_self] at h1 h2
  rw [he] at h1
  exact h1.trans h2.symm

/-- If the inspecting block is incomplete, it cannot help cover the outside escaping words. -/
theorem incomplete_block_cover (p : ι → ℕ) (support : ρ → Finset ι)
    (i : ι) (S P : Finset ρ) (hS : ∀ r∈S, i ∉ support r)
    (hP : ∀ r∈P, i ∈ support r) (hcard : P.card < p i)
    (h : RowCoverable p support (S ∪ P)) : RowCoverable p support S := by
  classical
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  intro w
  by_contra hn
  push Not at hn
  obtain ⟨f,hf,_⟩ := block_symbol_matching p support i S P hS hP a ha w hn
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Fintype.card_coe] at hle
  omega

/-- A full inspecting block forces all its remaining coordinates on every
outside escaping word. -/
theorem full_block_hits_outside (p : ι → ℕ) (support : ρ → Finset ι)
    (i : ι) (S P : Finset ρ) (hS : ∀ r∈S, i ∉ support r)
    (hP : ∀ r∈P, i ∈ support r) (hcard : P.card = p i)
    (a : ρ → Word p) (ha : RowCovers support (S ∪ P) a) (w : Word p)
    (hw : ∀ r∈S, ¬ RowHits support a r w) :
    ∀ r∈P, ∀ j∈support r, j ≠ i → w j = a r j := by
  classical
  obtain ⟨f,hf,hh⟩ := block_symbol_matching p support i S P hS hP a ha w hw
  have hC : Fintype.card (Fin (p i)) = Fintype.card ↥P := by simp [hcard]
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hC⟩).2
  intro r hr j hj hji
  obtain ⟨z,hz⟩ := hsur ⟨r,hr⟩
  have hz' := hh z
  rw [hz] at hz'
  simpa only [Function.update_of_ne hji] using hz' j hj

end Erdos1189
