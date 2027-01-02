module
public import Erdos1189.IntegerPolynomialCore
public import Erdos1189.RelaxedIrreducible
public import Erdos1189.TightMatchedBill
import Mathlib.Tactic.Tauto

@[expose] public section
namespace Erdos1189

/-- Exact inequality between the manuscript's actual enumerated R(k) and U(k). -/
theorem enumeratedR_le_relaxed (k : ℕ) (hk:5≤k) : enumeratedR k≤relaxedDivisorValue k := by
  classical
  let A := (irreducibleRoster k).image reciprocalWeight
  by_cases hA:A.Nonempty
  · have hm:=maxOrZero_mem A hA
    obtain ⟨S,hS,hEq⟩:=Finset.mem_image.mp hm
    obtain ⟨hI,hcard⟩:=(irreducibleRoster_spec k S).mp hS
    change maxOrZero A≤relaxedDivisorValue k
    rw [←hEq,←hcard]
    exact reciprocalWeight_le_relaxed S hI
  · obtain ⟨N,hN,hW⟩:=relaxed_attains (relaxedPeriods_nonempty hk)
    have hAe:A=∅:=Finset.not_nonempty_iff_eq_empty.mp hA
    change maxOrZero A≤relaxedDivisorValue k
    rw [hAe,maxOrZero,dite_eq_right (by simp),hW]
    exact reciprocalWeight_nonneg _

/-- The exact equality-case subfamily, rather than the larger divisor
relaxation. -/
noncomputable def tightRoster (k : ℕ) : Finset (Finset ℕ) :=
  (irreducibleRoster k).filter (fun S=>primePowerCost (commonPeriod S)=k-1)

noncomputable def enumeratedTightR (k : ℕ) : ℚ := maxOrZero ((tightRoster k).image reciprocalWeight)

theorem tightRoster_spec (k : ℕ) (S : Finset ℕ) :
    S∈tightRoster k ↔ Irreducible S ∧ S.card=k ∧ primePowerCost (commonPeriod S)=k-1 := by
  rw [tightRoster,Finset.mem_filter,irreducibleRoster_spec]
  tauto

theorem tightR_lower (k : ℕ) (S : Finset ℕ) (hS : S∈tightRoster k) :
    reciprocalWeight S≤enumeratedTightR k :=
  le_maxOrZero _ _ (Finset.mem_image.mpr ⟨S,hS,rfl⟩)

theorem tightR_attains (k : ℕ) (hk : (tightRoster k).Nonempty) :
    ∃ S∈tightRoster k,enumeratedTightR k=reciprocalWeight S := by
  obtain ⟨S,hS⟩:=hk
  have hNon : ((tightRoster k).image reciprocalWeight).Nonempty:=
    ⟨_,Finset.mem_image.mpr ⟨S,hS,rfl⟩⟩
  obtain ⟨T,hT,hW⟩:=Finset.mem_image.mp (maxOrZero_mem _ hNon)
  exact ⟨T,hT,hW.symm⟩

end Erdos1189
