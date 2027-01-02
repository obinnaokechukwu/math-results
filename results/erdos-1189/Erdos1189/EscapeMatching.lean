module
public import Erdos1189.DigitModel
public import Erdos1189.FiniteHall

@[expose] public section
open scoped BigOperators
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

abbrev DigitCopy (p : ι → ℕ) := Σ i : ι, Fin (p i-1)

def digitCopies (p : ι → ℕ) (U : Finset ι) : Finset (DigitCopy p) :=
  U.sigma fun _ => Finset.univ

omit [DecidableEq ι] in
theorem digitCopies_card (p : ι → ℕ) (U : Finset ι) :
    (digitCopies p U).card = digitCost p U := by
  simp [digitCopies, digitCost, Finset.card_sigma]

omit [DecidableEq ι] in
theorem digitCopies_mem (p : ι → ℕ) (U : Finset ι) (c : DigitCopy p) :
    c ∈ digitCopies p U ↔ c.1 ∈ U := by
  simp [digitCopies]

omit [DecidableEq ρ] in
/-- A matching of rows to digit copies permits a symbol avoiding all matched rows at each digit. -/
theorem matched_escape (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (R : Finset ρ) (a : ρ → Word p) (f : R → DigitCopy p)
    (hf : Function.Injective f) :
    ∃ w : Word p, ∀ r : R, w (f r).1 ≠ a r.val (f r).1 := by
  classical
  have hChoose : ∀ i, ∃ z : Fin (p i), ∀ r : R, (f r).1 = i → z ≠ a r.val i := by
    intro i
    let F : Finset R := Finset.univ.filter (fun r => (f r).1 = i)
    let A : Finset (Fin (p i)) := F.image fun r => a r.val i
    have hF : F.card ≤ p i - 1 := by
      have hsub : F.image f ⊆ digitCopies p {i} := by
        intro c hc
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
        exact (digitCopies_mem p {i} _).2 (Finset.mem_singleton.mpr (Finset.mem_filter.mp hr).2)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hf, digitCopies_card] at hle
      simpa [digitCost] using hle
    have hA : A.card < (Finset.univ : Finset (Fin (p i))).card := by
      have ha : A.card ≤ F.card := Finset.card_image_le
      simpa using (show A.card < p i by have := hp i; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hA
    refine ⟨z,fun r hr he => hz ?_⟩
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,he.symm⟩
  choose w hw using hChoose
  exact ⟨w,fun r => hw _ r rfl⟩

/-- Every nonempty projection onto actually used coordinates is covered by the incident rows. -/
theorem incident_projection_cover (p : ι → ℕ) (support : ρ → Finset ι)
    (R : Finset ρ) (hi : RowIrreducible p support R) (a : ρ → Word p)
    (ha : RowCovers support R a) (U : Finset ι) (hU : U.Nonempty)
    (hused : U ⊆ usedDigits support R) :
    ∀ w : Word p, ∃ r ∈ incidentRows support R U,
      ∀ i ∈ support r, i ∈ U → w i = a r i := by
  classical
  let N := incidentRows support R U
  have hNR : N ⊆ R := Finset.filter_subset _ _
  obtain ⟨i,hiU⟩ := hU
  obtain ⟨s,hs,his⟩ := Finset.mem_biUnion.mp (hused hiU)
  have hsN : s ∈ N := Finset.mem_filter.mpr ⟨hs,fun hd => (Finset.disjoint_left.mp hd his hiU).elim⟩
  have hProper : R \ N ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun h => by
    have hh : s ∈ R \ N := h.symm ▸ hs
    exact (Finset.mem_sdiff.mp hh).2 hsN⟩
  obtain ⟨v,hv⟩ := rowIrreducible_subset_escape hi hProper a
  intro w
  let z : Word p := fun i => if i ∈ U then w i else v i
  obtain ⟨r,hr,hR⟩ := ha z
  have hrN : r ∈ N := by
    by_contra hrnot
    have hdis : Disjoint (support r) U := by
      by_contra hh
      exact hrnot (Finset.mem_filter.mpr ⟨hr,hh⟩)
    apply hv r (Finset.mem_sdiff.mpr ⟨hr,hrnot⟩)
    intro i hi
    have hi' : i ∉ U := fun h => Finset.disjoint_left.mp hdis hi h
    simpa [z,hi'] using hR i hi
  exact ⟨r,hrN,fun i hi h => by simpa [z,h] using hR i hi⟩

end Erdos1189
