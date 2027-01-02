module
public import Erdos1189.DigitModel
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Erdos1189

/-- A monotone Boolean function on availability rows is represented by its
    finite truth table of true sublists. This representation keeps functions
    for distinct assignments separate. -/
abbrev CoverTruthTable (ρ : Type*) := Finset (Finset ρ)

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

/-- The single earlier assignment must work for every word restricted to U. -/
def ProjectedCovers {p : ι → ℕ} (support : ρ → Finset ι)
    (U : Finset ι) (a : ρ → Word p) (R : Finset ρ) : Prop :=
  ∀ w : Word p, ∃ r ∈ R, ∀ i ∈ U, i ∈ support r → w i = a r i

noncomputable def projectedTruth {p : ι → ℕ} (support : ρ → Finset ι)
    (U : Finset ι) (a : ρ → Word p) : CoverTruthTable ρ := by
  classical
  exact Finset.univ.filter (ProjectedCovers support U a)

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem mem_projectedTruth {p : ι → ℕ} (support : ρ → Finset ι)
    (U : Finset ι) (a : ρ → Word p) (R : Finset ρ) :
    R ∈ projectedTruth support U a ↔ ProjectedCovers support U a R := by
  classical
  simp [projectedTruth]

noncomputable def emptyTruth : CoverTruthTable ρ := by
  classical
  exact Finset.univ.filter Finset.Nonempty

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem projectedTruth_empty {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (support : ρ → Finset ι) (a : ρ → Word p) :
    projectedTruth support ∅ a = emptyTruth := by
  classical
  ext R
  rw [mem_projectedTruth]
  simp only [emptyTruth, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := h (fun i => ⟨0, hp i⟩)
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩ w
    exact ⟨r, hr, by simp⟩

/-- Rows available on fibre j of a new digit. The assignment b specifies the
    labelled partition of the incident rows; nonincident rows remain available. -/
def fibreRows {p : ι → ℕ} (support : ρ → Finset ι) (i : ι)
    (b : ρ → Fin (p i)) (j : Fin (p i)) (R : Finset ρ) : Finset ρ :=
  R.filter (fun r => i ∉ support r ∨ b r = j)

/-- The conjunction of restrictions in (rec), before any maximal pruning. -/
noncomputable def truthStep {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (b : ρ → Fin (p i)) (f : CoverTruthTable ρ) :
    CoverTruthTable ρ := by
  classical
  exact Finset.univ.filter (fun R => ∀ j : Fin (p i), fibreRows support i b j R ∈ f)

omit [Fintype ι] in
theorem mem_truthStep {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (b : ρ → Fin (p i)) (f : CoverTruthTable ρ) (R : Finset ρ) :
    R ∈ truthStep support i b f ↔
      ∀ j : Fin (p i), fibreRows support i b j R ∈ f := by
  classical
  simp [truthStep]

/-- Extend the actual assignment by assigning all incident rows their prescribed
    new symbols, with the same earlier assignment on every fibre. -/
def extendAssignment {p : ι → ℕ} (i : ι)
    (a : ρ → Word p) (b : ρ → Fin (p i)) : ρ → Word p :=
  fun r => Function.update (a r) i (b r)

omit [Fintype ι] in
theorem truthStep_projected {p : ι → ℕ} (support : ρ → Finset ι)
    (U : Finset ι) (i : ι) (hi : i ∉ U)
    (a : ρ → Word p) (b : ρ → Fin (p i)) :
    truthStep support i b (projectedTruth support U a) =
      projectedTruth support (insert i U) (extendAssignment i a b) := by
  classical
  ext R
  rw [mem_truthStep, mem_projectedTruth]
  constructor
  · intro h w
    have hf := (mem_projectedTruth support U a _).mp (h (w i))
    obtain ⟨r, hr, hmatch⟩ := hf w
    have hr' := Finset.mem_filter.mp hr
    refine ⟨r, hr'.1, ?_⟩
    intro j hj hjs
    rcases Finset.mem_insert.mp hj with he | hjU
    · subst j
      rcases hr'.2 with hnot | hb
      · exact False.elim (hnot hjs)
      · simpa only [extendAssignment, Function.update_self] using hb.symm
    · have hji : j ≠ i := fun hh => hi (hh ▸ hjU)
      simpa only [extendAssignment, Function.update_of_ne hji] using hmatch j hjU hjs
  · intro h j
    apply (mem_projectedTruth support U a _).mpr
    intro w
    let w' : Word p := Function.update w i j
    obtain ⟨r, hr, hmatch⟩ := h w'
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, ?_⟩
    · by_cases his : i ∈ support r
      · right
        have he := hmatch i (Finset.mem_insert_self i U) his
        simpa only [w', extendAssignment, Function.update_self] using he.symm
      · exact Or.inl his
    · intro k hk hks
      have hki : k ≠ i := fun hh => hi (hh ▸ hk)
      have he := hmatch k (Finset.mem_insert_of_mem hk) hks
      simpa only [w', extendAssignment, Function.update_of_ne hki] using he

omit [Fintype ι] in
theorem truthStep_mono {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (b : ρ → Fin (p i)) {f g : CoverTruthTable ρ} (h : f ⊆ g) :
    truthStep support i b f ⊆ truthStep support i b g := by
  intro R hR
  apply (mem_truthStep support i b g R).mpr
  intro j
  exact h ((mem_truthStep support i b f R).mp hR j)

end Erdos1189
