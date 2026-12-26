module
public import SharpSparseBases.AlgorithmScoreWidth
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

/-- Fraction normalization never increases either physical width.
This binds the exact unreduced size theorem to the actual Rat fields
used by the source cleared-score machine. -/
theorem RationalFits_normalized {w:ℕ} {q:ℚ} (h:RationalFits w q):
    q.num.natAbs≤2^w ∧ q.den≤2^w := by
  obtain ⟨x,hx,hf⟩:=h
  have he : q=Rat.divInt x.numerator (x.denominator:ℤ) := by
    rw [←hx,Fraction.value,Rat.divInt_eq_div]
    simp
  have hden : (x.denominator:ℤ)≠0 := by exact_mod_cast x.positive.ne'
  have hd:q.den∣x.denominator := Int.natCast_dvd_natCast.mp (by
    rw [he]
    exact Rat.den_dvd _ _)
  refine ⟨?_,(Nat.le_of_dvd x.positive hd).trans hf.2⟩
  by_cases hz:x.numerator=0
  · rw [he,hz]
    simp
  · have hdvd:q.num∣x.numerator := by rw [he];exact Rat.num_dvd _ hden
    obtain ⟨z,hz'⟩:=hdvd
    have hh:q.num.natAbs∣x.numerator.natAbs:=⟨z.natAbs,by rw [hz',Int.natAbs_mul]⟩
    have hp:0<x.numerator.natAbs:=by omega
    exact (Nat.le_of_dvd hp hh).trans hf.1

theorem signedTerm_normalized_bounds {b N C R:ℕ} (hN:0<N) (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (t:CoefficientTerm (ColumnToken b N)) (ht:t∈signedTerms b g k I marks):
    t.multiplier.num.natAbs≤2^signedTermWidth R C N b g k ∧
      t.multiplier.den≤2^signedTermWidth R C N b g k :=
  RationalFits_normalized (signedTerm_multiplier hN g k I marks t ht)

end SharpSparseBases.Algorithm
