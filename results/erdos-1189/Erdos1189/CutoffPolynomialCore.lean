module
public import Erdos1189.IntegerPolynomialCore
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

def cutoffUniverse (x : ℕ) : Finset ℕ := Finset.Icc 2 x

theorem cutoffUniverse_valid (x : ℕ) : ValidModuli (cutoffUniverse x) :=
  fun _n hn=>(Finset.mem_Icc.mp hn).1

noncomputable def cutoffRoster (x : ℕ) : Finset (Finset ℕ) :=
  recurrenceModuli (cutoffUniverse x)

theorem cutoffRoster_spec (x : ℕ) (S : Finset ℕ) :
    S∈cutoffRoster x ↔ Irreducible S ∧ modulusMaximum S≤x := by
  rw [cutoffRoster,recurrenceModuli_spec _ (cutoffUniverse_valid x),modulusMaximum_le_iff]
  constructor
  · rintro ⟨hs,hi⟩
    exact ⟨hi,fun n hn=>(Finset.mem_Icc.mp (hs hn)).2⟩
  · rintro ⟨hi,hs⟩
    exact ⟨fun n hn=>Finset.mem_Icc.mpr ⟨hi.1.1 n hn,hs n hn⟩,hi⟩

/-- Literal coefficient roster P_x, one monomial z^|S| per irreducible
set with largest modulus at most x. -/
noncomputable def cutoffPolynomial (x : ℕ) : ℕ→₀ℕ :=
  ∑ S∈cutoffRoster x,Finsupp.single S.card 1

theorem cutoffPolynomial_apply (x k : ℕ) :
    cutoffPolynomial x k=((cutoffRoster x).filter fun S=>S.card=k).card := by
  classical
  rw [cutoffPolynomial,sum_apply]
  simp [Finsupp.single_apply,eq_comm]

noncomputable def enumeratedCutoffR (x : ℕ) : ℚ :=
  maxOrZero ((cutoffRoster x).image reciprocalWeight)

theorem cutoffRoster_zero_one (x : ℕ) (hx : x≤1) : cutoffRoster x=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hI,hM⟩:=(cutoffRoster_spec x S).mp hS
  obtain ⟨n,hn⟩:=coverable_nonempty hI.1
  have hle := (modulusMaximum_le_iff S x).mp hM n hn
  have hv := hI.1.1 n hn
  omega

theorem cutoffPolynomial_zero_one (x : ℕ) (hx : x≤1) : cutoffPolynomial x=0 := by
  simp [cutoffPolynomial,cutoffRoster_zero_one x hx]

theorem cutoffRoster_size (x k : ℕ) :
    (cutoffRoster x).filter (fun S=>S.card=k) =
    (irreducibleRoster k).filter (fun S=>modulusMaximum S≤x) := by
  ext S
  rw [Finset.mem_filter,Finset.mem_filter,cutoffRoster_spec,irreducibleRoster_spec]
  exact ⟨fun ⟨⟨hI,hM⟩,hc⟩=>⟨⟨hI,hc⟩,hM⟩,
    fun ⟨⟨hI,hc⟩,hM⟩=>⟨⟨hI,hM⟩,hc⟩⟩

end Erdos1189
