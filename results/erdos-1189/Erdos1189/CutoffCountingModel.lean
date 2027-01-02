module
public import Erdos1189.CutoffPolynomialCore
public import Erdos1189.AvailableMassError
public import Erdos1189.FixedSizeTail
public import Erdos1189.LocalHall
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

noncomputable def binaryEntropy (u:ℝ) : ℝ := -u*Real.log u-(1-u)*Real.log (1-u)

noncomputable def highCutoffRoster (x:ℕ) (γ:ℝ) : Finset (Finset ℕ) :=
  (cutoffRoster x).filter (fun S=>(3/2-Real.log 2-γ)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ))

theorem highCutoffRoster_spec (x:ℕ) (γ:ℝ) (S:Finset ℕ) :
    S∈highCutoffRoster x γ ↔ Irreducible S ∧ modulusMaximum S≤x ∧
      (3/2-Real.log 2-γ)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ) := by
  rw [highCutoffRoster,Finset.mem_filter,cutoffRoster_spec]
  tauto

/-- Every used prime requires its first digit to inspect at least p rows,
even when all other assignments may change. -/
theorem used_prime_rows_card (S:Finset ℕ) (hI:Irreducible S) (p:ℕ) (hp:p.Prime)
    (hd:p∣commonPeriod S) : p≤(S.filter (fun n=>p∣n)).card := by
  classical
  let N:=commonPeriod S
  have hN:N≠0:=(period_pos hI.1.1).ne'
  have hmem:p∈N.primeFactors:=hp.mem_primeFactors hd hN
  have hfac:1≤N.factorization p:=hp.factorization_pos_of_dvd hN hd
  let i:Digit N:=⟨(p,1),(mem_digitLocations N p 1).mpr ⟨hmem,le_rfl,hfac⟩⟩
  have hR:= (irreducible_iff_primeDigit S hI.1.1).mp hI
  have hu:({i}:Finset (Digit N))⊆usedDigits (modulusSupport N) S:=by
    rw [usedDigits_commonPeriod S hI.1.1]
    exact Finset.subset_univ _
  have hHall:=local_hall (digitAlphabet N) (digitAlphabet_ge_two N) (modulusSupport N) S hR {i}
    (Finset.singleton_nonempty _) hu
  have hRows : incidentRows (modulusSupport N) S {i}=S.filter (fun n=>p∣n) := by
    ext n
    rw [mem_incidentRows,Finset.mem_filter]
    simp only [Finset.disjoint_singleton_right,not_not]
    rw [mem_modulusSupport]
    simp [i,digitAlphabet,digitLevel]
  rw [hRows,digitCost,Finset.sum_singleton] at hHall
  change 1+(p-1)≤_ at hHall
  omega

/-- Every irreducible set below x belongs to the actual available universe. -/
theorem irreducible_subset_available (S:Finset ℕ) (hI:Irreducible S) (x:ℕ)
    (hMax:modulusMaximum S≤x) : S⊆availableModuli x := by
  intro n hn
  have hnx: n≤x:=(modulusMaximum_le_iff S x).mp hMax n hn
  have hn2:=hI.1.1 n hn
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2,hnx⟩,?_⟩
  intro p hp
  have hpr:=Nat.prime_of_mem_primeFactors hp
  have hpd:=Nat.dvd_of_mem_primeFactors hp
  have hRows:=used_prime_rows_card S hI p hpr (hpd.trans (modulus_dvd_period hn))
  have hsub:S.filter (fun n=>p∣n)⊆largeMultiples x p:=by
    intro m hm
    obtain ⟨hmS,hmD⟩:=Finset.mem_filter.mp hm
    exact (mem_largeMultiples hpr.pos).mpr ⟨by have h:=hI.1.1 m hmS;omega,
      (modulusMaximum_le_iff S x).mp hMax m hmS,hmD⟩
  have hcard:=hRows.trans (Finset.card_le_card hsub)
  rw [largeMultiples] at hcard
  have hle := (Finset.card_image_le (s:=Finset.Icc 1 (x/p)) (f:=fun j=>p*j))
  have h := hcard.trans hle
  have hpDiv : p≤x/p:=by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
  exact (Nat.le_div_iff_mul_le hpr.pos).mp hpDiv

theorem cutoff_roster_subset_available (x:ℕ) : ∀ S∈cutoffRoster x,S⊆availableModuli x :=
  fun S hS=>irreducible_subset_available S ((cutoffRoster_spec x S).mp hS).1 x ((cutoffRoster_spec x S).mp hS).2

end Erdos1189
