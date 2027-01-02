module
public import Erdos1189.RecurrencePruning

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

/-- The final disjunction, taken only after all digits are processed. -/
noncomputable def finalTruth {p : ι → ℕ} (support : ρ → Finset ι)
    (is : List ι) : CoverTruthTable ρ := by
  classical
  exact (recurrenceTruth (p := p) support is).biUnion id

/-- Minimal true sublists of the actual finite recurrence. -/
noncomputable def enumerateIrreducible {p : ι → ℕ}
    (support : ρ → Finset ι) (is : List ι) : Finset (Finset ρ) := by
  classical
  let F := finalTruth (p := p) support is
  exact F.filter fun R => ∀ T ∈ F, ¬ T ⊂ R

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
theorem projectedCovers_of_full {p : ι → ℕ} (support : ρ → Finset ι)
    (U : Finset ι) (hU : ∀ i, i ∈ U) (a : ρ → Word p) (R : Finset ρ) :
    ProjectedCovers support U a R ↔ RowCovers support R a := by
  constructor
  · intro h w
    obtain ⟨r, hr, hhit⟩ := h w
    exact ⟨r, hr, fun i hi => hhit i (hU i) hi⟩
  · intro h w
    obtain ⟨r, hr, hhit⟩ := h w
    exact ⟨r, hr, fun i _ hi => hhit i hi⟩

omit [Fintype ι] in
theorem finalTruth_spec {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (support : ρ → Finset ι) (is : List ι) (hi : is.Nodup)
    (hfull : ∀ i, i ∈ is) (R : Finset ρ) :
    R ∈ finalTruth (p := p) support is ↔ RowCoverable p support R := by
  classical
  have hU : ∀ i, i ∈ is.toFinset := fun i => List.mem_toFinset.mpr (hfull i)
  simp only [finalTruth, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨f, hf, hR⟩
    obtain ⟨a, ha⟩ := recurrenceTruth_sound hp support is hi f hf
    refine ⟨a, (projectedCovers_of_full support _ hU a R).mp ?_⟩
    rw [ha] at hR
    exact (mem_projectedTruth support _ a R).mp hR
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf, hsub⟩ := recurrenceTruth_complete hp support is hi a
    exact ⟨f, hf, hsub ((mem_projectedTruth support _ a R).mpr
      ((projectedCovers_of_full support _ hU a R).mpr ha))⟩

omit [Fintype ι] in
/-- Exact theorem for (rec): its minimal true sets are precisely irreducible
    labelled sublists, with arbitrary reassignment allowed after each deletion. -/
theorem enumerateIrreducible_spec {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (support : ρ → Finset ι) (is : List ι) (hi : is.Nodup)
    (hfull : ∀ i, i ∈ is) (R : Finset ρ) :
    R ∈ enumerateIrreducible (p := p) support is ↔ RowIrreducible p support R := by
  classical
  rw [enumerateIrreducible, Finset.mem_filter]
  constructor
  · rintro ⟨hR, hmin⟩
    refine ⟨(finalTruth_spec hp support is hi hfull R).mp hR, ?_⟩
    intro T hTR hT
    exact hmin T ((finalTruth_spec hp support is hi hfull T).mpr hT) hTR
  · rintro ⟨hR, hmin⟩
    refine ⟨(finalTruth_spec hp support is hi hfull R).mpr hR, ?_⟩
    intro T hT hTR
    exact hmin T hTR ((finalTruth_spec hp support is hi hfull T).mp hT)

omit [Fintype ι] in
/-- Every output row set has a covering assignment returned by tracing a
    retained table through the same recurrence. No class deletion is tested
    only against an earlier fixed assignment. -/
theorem enumerateIrreducible_witness {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (support : ρ → Finset ι) (is : List ι) (hi : is.Nodup)
    (hfull : ∀ i, i ∈ is) (R : Finset ρ)
    (hR : R ∈ enumerateIrreducible (p := p) support is) :
    ∃ a : ρ → Word p, RowCovers support R a :=
  ((enumerateIrreducible_spec hp support is hi hfull R).mp hR).1

end Erdos1189
