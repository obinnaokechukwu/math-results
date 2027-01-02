module
public import Erdos1189.RecurrenceCore

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

/-- All labelled choices of a partition of incident rows at the next digit.
    Assignments to nonincident rows are redundant, and finite image removes
    the resulting duplicate tables. -/
noncomputable def rawTruthStep {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (S : Finset (CoverTruthTable ρ)) :
    Finset (CoverTruthTable ρ) := by
  classical
  exact S.biUnion fun f => (Finset.univ : Finset (ρ → Fin (p i))).image
    (fun b => truthStep support i b f)

omit [Fintype ι] in
theorem mem_rawTruthStep {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (S : Finset (CoverTruthTable ρ)) (g : CoverTruthTable ρ) :
    g ∈ rawTruthStep (p := p) support i S ↔
      ∃ f ∈ S, ∃ b : ρ → Fin (p i), truthStep support i b f = g := by
  classical
  simp [rawTruthStep]

/-- Pointwise maximal truth tables, equivalently maximal by subset inclusion. -/
noncomputable def maximalTruth (S : Finset (CoverTruthTable ρ)) :
    Finset (CoverTruthTable ρ) := by
  classical
  exact S.filter (fun f => ∀ g ∈ S, f ⊆ g → g ⊆ f)

theorem mem_maximalTruth (S : Finset (CoverTruthTable ρ)) (f : CoverTruthTable ρ) :
    f ∈ maximalTruth S ↔ f ∈ S ∧ ∀ g ∈ S, f ⊆ g → g ⊆ f := by
  classical
  simp [maximalTruth]

/-- Each discarded table is contained in an actual retained one, not in
    a union of unrelated earlier assignments. -/
theorem exists_maximalTruth (S : Finset (CoverTruthTable ρ))
    (f : CoverTruthTable ρ) (hf : f ∈ S) :
    ∃ g ∈ maximalTruth S, f ⊆ g := by
  classical
  let L := S.filter (fun g => f ⊆ g)
  have hfL : f ∈ L := Finset.mem_filter.mpr ⟨hf, fun _ h => h⟩
  obtain ⟨g, hgL, hmax⟩ := Finset.exists_max_image L Finset.card ⟨f, hfL⟩
  have hg := Finset.mem_filter.mp hgL
  refine ⟨g, (mem_maximalTruth S g).mpr ⟨hg.1, ?_⟩, hg.2⟩
  intro l hl hgl
  have hlL : l ∈ L := Finset.mem_filter.mpr ⟨hl, hg.2.trans hgl⟩
  have he : g = l := Finset.eq_of_subset_of_card_le hgl (hmax l hlL)
  rw [he]

/-- Recurrence (rec), processing the input list from its end. The empty
    support case is the single nonemptiness function. Reversing the desired
    digit order gives the manuscript's left-to-right recurrence. -/
noncomputable def recurrenceTruth {p : ι → ℕ} (support : ρ → Finset ι) :
    List ι → Finset (CoverTruthTable ρ)
  | [] => {emptyTruth}
  | i :: is => maximalTruth (rawTruthStep (p := p) support i (recurrenceTruth (p := p) support is))

omit [Fintype ι] in
/-- Every retained table has a single assignment witness, constructed by
    tracing an actual earlier table and its partition at each recurrence. -/
theorem recurrenceTruth_sound {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (support : ρ → Finset ι) (is : List ι) (hi : is.Nodup) :
    ∀ f ∈ recurrenceTruth (p := p) support is, ∃ a : ρ → Word p,
      f = projectedTruth support is.toFinset a := by
  classical
  induction is with
  | nil =>
    intro f hf
    rw [recurrenceTruth] at hf
    have he : f = emptyTruth := Finset.mem_singleton.mp hf
    let a : ρ → Word p := fun _ i => ⟨0, hp i⟩
    refine ⟨a, ?_⟩
    simpa only [List.toFinset_nil, projectedTruth_empty hp] using he
  | cons i is ih =>
    intro f hf
    have hnd := List.nodup_cons.mp hi
    have hiU : i ∉ is.toFinset := by simpa using hnd.1
    rw [recurrenceTruth] at hf
    have hraw : f ∈ rawTruthStep (p := p) support i (recurrenceTruth (p := p) support is) :=
      ((mem_maximalTruth _ _).mp hf).1
    obtain ⟨g, hg, b, hb⟩ := (mem_rawTruthStep (p := p) support i _ f).mp hraw
    obtain ⟨a, ha⟩ := ih hnd.2 g hg
    refine ⟨extendAssignment i a b, ?_⟩
    calc
      f = truthStep support i b g := hb.symm
      _ = truthStep support i b (projectedTruth support is.toFinset a) := by rw [ha]
      _ = projectedTruth support (i :: is).toFinset (extendAssignment i a b) := by
        simpa only [List.toFinset_cons] using truthStep_projected support is.toFinset i hiU a b

omit [Fintype ι] in
/-- Every admissible assignment is dominated by an actual retained table.
    This is the precise invariant permitting maximal pruning after each digit. -/
theorem recurrenceTruth_complete {p : ι → ℕ} (hp : ∀ i, 0 < p i)
    (support : ρ → Finset ι) (is : List ι) (hi : is.Nodup)
    (a : ρ → Word p) :
    ∃ f ∈ recurrenceTruth (p := p) support is,
      projectedTruth support is.toFinset a ⊆ f := by
  classical
  induction is with
  | nil =>
    rw [recurrenceTruth]
    refine ⟨emptyTruth, Finset.mem_singleton_self _, ?_⟩
    simp only [List.toFinset_nil, projectedTruth_empty hp]
    exact fun _ h => h
  | cons i is ih =>
    have hnd := List.nodup_cons.mp hi
    have hiU : i ∉ is.toFinset := by simpa using hnd.1
    obtain ⟨f, hf, hsub⟩ := ih hnd.2
    let b : ρ → Fin (p i) := fun r => a r i
    let g := truthStep support i b f
    have hg : g ∈ rawTruthStep (p := p) support i (recurrenceTruth (p := p) support is) :=
      (mem_rawTruthStep (p := p) support i _ g).mpr ⟨f, hf, b, rfl⟩
    obtain ⟨G, hG, hgG⟩ := exists_maximalTruth _ g hg
    rw [recurrenceTruth]
    refine ⟨G, hG, ?_⟩
    have ha : extendAssignment i a b = a := by
      funext r j
      by_cases hji : j = i
      · subst j
        simp only [extendAssignment, Function.update_self, b]
      · simp only [extendAssignment, Function.update_of_ne hji]
    rw [List.toFinset_cons, ← ha, ← truthStep_projected support is.toFinset i hiU a b]
    exact (truthStep_mono support i b hsub).trans hgG

end Erdos1189
