module
public import Erdos1189.ActualReciprocalMatching
public import Erdos1189.HarmonicMultiples
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Per-prime contribution to the actual matched prime-power digit charge. -/
def primeDigitHarmonic (p e:ℕ) : ℚ :=
  ∑ j∈Icc 1 e,(((p^j:ℕ):ℚ)⁻¹)*harmonic (p-1)

theorem digitHarmonicSum_eq (N:ℕ) : digitHarmonicSum N=
    ∑ p∈N.primeFactors,primeDigitHarmonic p (N.factorization p) := by
  classical
  unfold digitHarmonicSum
  rw [Finset.univ_eq_attach (digitLocations N)]
  change (∑ i∈(digitLocations N).attach,(((i.val.1^i.val.2:ℕ):ℚ)⁻¹)*harmonic (i.val.1-1))=_
  rw [Finset.sum_attach (digitLocations N) (fun i:ℕ×ℕ=>(((i.1^i.2:ℕ):ℚ)⁻¹)*harmonic (i.1-1))]
  have hD:Set.PairwiseDisjoint (↑N.primeFactors:Set ℕ)
      (fun p=>(Finset.Icc 1 (N.factorization p)).image (fun j=>(p,j))) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    obtain ⟨j,_,hja⟩:=Finset.mem_image.mp hqa
    obtain ⟨k,_,hkb⟩:=Finset.mem_image.mp hqb
    exact hab ((congrArg Prod.fst hja).trans (congrArg Prod.fst hkb).symm)
  unfold digitLocations
  rw [Finset.sum_biUnion hD]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_image (fun a _ b _ h=>congrArg Prod.snd h)]
  rfl

theorem inv_prime_pow_sum_formula (p e : ℕ) (hp:2≤p) :
    (∑ j∈range e,(((p^(j+1):ℕ):ℚ)⁻¹))=(1-(((p^e:ℕ):ℚ)⁻¹))/((p:ℚ)-1) := by
  have hp0:0<(p:ℚ):=by exact_mod_cast (show 0<p by omega)
  have hp1:1<(p:ℚ):=by exact_mod_cast (show 1<p by omega)
  induction e with
  | zero=>simp
  | succ e ih=>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.cast_mul]
    have hpow : (((p^e:ℕ):ℚ))≠0:=by positivity
    field_simp [hpow,hp0.ne',(sub_pos.mpr hp1).ne']
    ring

theorem primeDigitHarmonic_formula (p e:ℕ) (hp:2≤p) :
    primeDigitHarmonic p e=(1-(((p^e:ℕ):ℚ)⁻¹))*harmonic (p-1)/((p:ℚ)-1) := by
  unfold primeDigitHarmonic
  have he : (∑ j∈Icc 1 e,(((p^j:ℕ):ℚ)⁻¹))=∑ j∈range e,(((p^(j+1):ℕ):ℚ)⁻¹) := by
    rw [Finset.range_eq_Ico,Finset.sum_Ico_add' (fun j:ℕ=>(((p^j:ℕ):ℚ)⁻¹)) 0 e (c:=1)]
    simp only [Nat.zero_add,Finset.Ico_add_one_right_eq_Icc]
  rw [←Finset.sum_mul,he,inv_prime_pow_sum_formula p e hp]
  ring

theorem primeDigitHarmonic_le_full (p e:ℕ) (hp:2≤p) :
    primeDigitHarmonic p e≤harmonic (p-1)/((p:ℚ)-1) := by
  rw [primeDigitHarmonic_formula p e hp]
  have hp1:1<(p:ℚ):=by exact_mod_cast (show 1<p by omega)
  have hh:0≤harmonic (p-1):=by simpa only [harmonic_zero] using harmonic_mono_nat (Nat.zero_le (p-1))
  have he : 1-(((p^e:ℕ):ℚ)⁻¹)≤1:=sub_le_self _ (by positivity)
  exact div_le_div_of_nonneg_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he hh) (sub_nonneg.mpr hp1.le)

/-- Exact difference between the full digit series and its retained prefix. -/
theorem primeDigitHarmonic_loss (p e:ℕ) (hp:2≤p) :
    harmonic (p-1)/((p:ℚ)-1)-primeDigitHarmonic p e=
      (((p^e:ℕ):ℚ)⁻¹)*harmonic (p-1)/((p:ℚ)-1) := by
  rw [primeDigitHarmonic_formula p e hp]
  ring

end Erdos1189
