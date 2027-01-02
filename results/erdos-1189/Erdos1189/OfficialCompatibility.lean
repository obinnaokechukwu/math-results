module
public import Erdos1189.OfficialDefinitions
public import Erdos1189.IntegerPolynomial
public import Erdos1189.FixedSizeTail
public import Erdos1189.InfiniteDivisorFamilies
public import Mathlib.NumberTheory.Divisors
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The catalog's congruence model uses the same arbitrary integer assignments
and the same strict validity condition as the manuscript. -/
theorem official_covering_iff (M : Finset ℕ) :
    IsCoveringSet M ↔ Coverable M := by
  constructor
  · rintro ⟨hvalid,a,ha⟩
    refine ⟨fun n hn=>by have := hvalid n hn; omega,a,?_⟩
    intro z
    obtain ⟨m,hm,hz⟩:=ha z
    exact ⟨m,hm,Int.modEq_iff_dvd.mp hz.symm⟩
  · rintro ⟨hvalid,a,ha⟩
    refine ⟨fun n hn=>by have := hvalid n hn; omega,a,?_⟩
    intro z
    obtain ⟨m,hm,hz⟩:=ha z
    exact ⟨m,hm,(Int.modEq_iff_dvd.mpr hz).symm⟩

theorem official_irreducible_iff (M : Finset ℕ) :
    IsIrreducibleCoveringSet M ↔ Irreducible M := by
  simp only [IsIrreducibleCoveringSet,Irreducible,official_covering_iff]

theorem official_roster_eq (k : ℕ) :
    {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card=k} =
      ((irreducibleRoster k):Set (Finset ℕ)) := by
  ext M
  exact (and_congr (official_irreducible_iff M) Iff.rfl).trans (irreducibleRoster_spec k M).symm

theorem official_count_eq (k : ℕ) : irreducibleCount k=enumeratedI k := by
  rw [irreducibleCount,official_roster_eq,Set.ncard_coe_finset]
  rfl

theorem modulusMaximum_isGreatest (M : Finset ℕ) (hM : M.Nonempty) :
    IsGreatest (M : Set ℕ) (modulusMaximum M) := by
  refine ⟨modulusMaximum_mem M hM,?_⟩
  intro n hn
  rw [modulusMaximum,dite_eq_left hM]
  exact Finset.le_max' _ _ hn

theorem official_largest_eq (k : ℕ) :
    largestModulus k=(((irreducibleRoster k).image modulusMaximum):Set ℕ) := by
  classical
  ext n
  constructor
  · rintro ⟨M,hM,hcard,hn⟩
    have hI := (official_irreducible_iff M).mp hM
    have hG := modulusMaximum_isGreatest M (coverable_nonempty hI.1)
    have he : modulusMaximum M=n := le_antisymm (hn.2 hG.1) (hG.2 hn.1)
    exact Finset.mem_image.mpr ⟨M,(irreducibleRoster_spec k M).mpr ⟨hI,hcard⟩,he⟩
  · intro hn
    obtain ⟨M,hM,he⟩:=Finset.mem_image.mp hn
    obtain ⟨hI,hcard⟩:=(irreducibleRoster_spec k M).mp hM
    exact ⟨M,(official_irreducible_iff M).mpr hI,hcard,
      he ▸ modulusMaximum_isGreatest M (coverable_nonempty hI.1)⟩

theorem official_weight_eq (M : Finset ℕ) :
    (∑ m∈M,(m:ℝ)⁻¹)=(reciprocalWeight M:ℝ) := by
  simpa only [reciprocalMass,one_div] using reciprocalMass_eq_weight M

theorem official_reciprocal_eq (k : ℕ) : maxReciprocalSum k=(enumeratedR k:ℝ) := by
  classical
  by_cases hk : 5≤k
  · obtain ⟨⟨M,hM,hcard,he⟩,hupper⟩:=enumeratedR_spec k hk
    have hG : IsGreatest {s : ℝ | ∃ M : Finset ℕ,
        IsIrreducibleCoveringSet M ∧ M.card=k ∧ s=∑ m∈M,(m:ℝ)⁻¹}
        (enumeratedR k:ℝ) := by
      refine ⟨⟨M,(official_irreducible_iff M).mpr hM,hcard,?_⟩,?_⟩
      · rw [official_weight_eq,he]
      · rintro s ⟨N,hN,hNcard,hs⟩
        rw [hs,official_weight_eq]
        exact_mod_cast hupper N ((official_irreducible_iff N).mp hN) hNcard
    exact hG.csSup_eq
  · have he : ({s : ℝ | ∃ M : Finset ℕ,IsIrreducibleCoveringSet M ∧ M.card=k ∧
        s=∑ m∈M,(m:ℝ)⁻¹}:Set ℝ)=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨M,hM,hcard,_⟩
      exact hk (hcard ▸ irreducible_size_ge_five M ((official_irreducible_iff M).mp hM))
    have hRoster : irreducibleRoster k=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro M hM
      obtain ⟨hI,hcard⟩:=(irreducibleRoster_spec k M).mp hM
      exact hk (hcard ▸ irreducible_size_ge_five M hI)
    rw [maxReciprocalSum,he,Real.sSup_empty,enumeratedR,hRoster]
    simp [maxOrZero]

theorem official_divisors_eq (N : ℕ) :
    N.divisors.filter (1 < ·)=nontrivialDivisors N := by
  classical
  ext n
  simp only [Finset.mem_filter,Nat.mem_divisors,nontrivialDivisors,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd,hN⟩,hn⟩
    exact ⟨⟨by omega,Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd⟩,hd⟩
  · rintro ⟨⟨hn,hnN⟩,hd⟩
    exact ⟨⟨hd,by omega⟩,by omega⟩

end Erdos1189
