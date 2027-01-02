module
public import Erdos1189.MertensReciprocal
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

theorem prime_filter_eq_primesLE (N:ℕ) :
    (Icc 0 N).filter Nat.Prime=Nat.primesLE N := by
  ext p
  simp only [mem_filter,mem_Icc,Nat.zero_le,true_and,Nat.mem_primesLE]

theorem largePrimes_primeWindow (X:ℕ) :
    largePrimes X = Nat.primesLE X \ Nat.primesLE ⌊Real.sqrt (X:ℝ)⌋₊ := by
  ext p
  have hs : X<p*p ↔ Real.sqrt (X:ℝ)<(p:ℝ) := by
    rw [Real.sqrt_lt (by positivity) (by positivity),pow_two,←Nat.cast_mul]
    norm_cast
  rw [largePrimes,mem_filter,mem_Icc,mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
    Nat.le_floor_iff (Real.sqrt_nonneg _)]
  constructor
  · rintro ⟨⟨hp2,hpX⟩,hp,h⟩
    refine ⟨⟨hpX,hp⟩,?_⟩
    exact fun hsmall => not_le_of_gt (hs.mp h) hsmall.1
  · rintro ⟨⟨hpX,hp⟩,hn⟩
    refine ⟨⟨hp.two_le,hpX⟩,hp,hs.mpr ?_⟩
    exact lt_of_not_ge fun he=>hn ⟨he,hp⟩

theorem primeWindow_subset (X:ℕ) :
    Nat.primesLE ⌊Real.sqrt (X:ℝ)⌋₊⊆Nat.primesLE X := by
  have hs:⌊Real.sqrt (X:ℝ)⌋₊≤X := by
    by_cases h:X=0
    · simp [h]
    · have hX:1≤(X:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hS:Real.sqrt (X:ℝ)≤(X:ℝ) := by
        have hsquare:=Real.sq_sqrt (by positivity : 0≤(X:ℝ))
        have hs1:1≤Real.sqrt (X:ℝ):=by simpa using Real.sqrt_le_sqrt hX
        nlinarith
      simpa only [Nat.floor_natCast] using Nat.floor_le_floor hS
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hs,(Nat.mem_primesLE.mp hp).2⟩

theorem primeWindow_reciprocal (X:ℕ) :
    (∑ p ∈ largePrimes X, (p:ℝ)⁻¹) =
      primeReciprocalHarmonic (X:ℝ)-primeReciprocalHarmonic (Real.sqrt (X:ℝ)) := by
  have hsum := Finset.sum_sdiff (f:=fun p:ℕ=>(p:ℝ)⁻¹) (primeWindow_subset X)
  unfold primeReciprocalHarmonic
  rw [Nat.floor_natCast,prime_filter_eq_primesLE,prime_filter_eq_primesLE,largePrimes_primeWindow]
  linarith

theorem primeWindow_log_reciprocal (X:ℕ) :
    (∑ p ∈ largePrimes X, Real.log (p:ℝ)/(p:ℝ)) =
      primeLogHarmonic (X:ℝ)-primeLogHarmonic (Real.sqrt (X:ℝ)) := by
  have hsum := Finset.sum_sdiff (f:=fun p:ℕ=>Real.log (p:ℝ)/(p:ℝ)) (primeWindow_subset X)
  rw [primeLogHarmonic_eq_prime_sum,primeLogHarmonic_eq_prime_sum,Nat.floor_natCast,
    prime_filter_eq_primesLE,prime_filter_eq_primesLE,largePrimes_primeWindow]
  linarith

private theorem sqrt_cutoff_lower {X:ℕ} (hX:4≤X) :
    2≤Real.sqrt (X:ℝ) := by
  have h4: (4:ℝ)≤(X:ℝ) := by exact_mod_cast hX
  apply Real.le_sqrt_of_sq_le
  simpa only [show (2:ℝ)^2=4 by norm_num] using h4

/-- Exact quantitative reciprocal error on the window (sqrt X, X]. -/
theorem primeWindow_reciprocal_error :
    ∃ C:ℝ,0≤C∧∀ X:ℕ,4≤X→
      |(∑ p∈largePrimes X,(p:ℝ)⁻¹)-Real.log 2|≤C/Real.log (X:ℝ) := by
  obtain ⟨K,hK,herr⟩:=primeReciprocalHarmonic_error
  refine ⟨3*K,by linarith,?_⟩
  intro X hX
  have hX':(2:ℝ)≤(X:ℝ):=by exact_mod_cast (show 2≤X by omega)
  have hs:=sqrt_cutoff_lower hX
  have hl:0<Real.log (X:ℝ):=Real.log_pos (by linarith)
  have hlog:=Real.log_sqrt (by positivity : 0≤(X:ℝ))
  have hloglog : Real.log (Real.log (X:ℝ))-Real.log (Real.log (Real.sqrt (X:ℝ)))=Real.log 2 := by
    rw [hlog,Real.log_div hl.ne' (by norm_num)]
    ring
  have he :
      (∑ p∈largePrimes X,(p:ℝ)⁻¹)-Real.log 2 =
       (primeReciprocalHarmonic (X:ℝ)-Real.log (Real.log (X:ℝ))-mertensReciprocalConstant) -
       (primeReciprocalHarmonic (Real.sqrt (X:ℝ))-Real.log (Real.log (Real.sqrt (X:ℝ)))-mertensReciprocalConstant) := by
    rw [primeWindow_reciprocal]
    linarith
  rw [he]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ K/Real.log (X:ℝ)+K/Real.log (Real.sqrt (X:ℝ)) := add_le_add (herr _ hX') (herr _ hs)
    _ = _ := by rw [hlog];field_simp;ring

/-- Exact quantitative uniform error for the log-weighted window sum. -/
theorem primeWindow_log_reciprocal_error :
    ∃ C:ℝ,0≤C∧∀ X:ℕ,4≤X→
      |(∑ p∈largePrimes X,Real.log (p:ℝ)/(p:ℝ))-Real.log (X:ℝ)/2|≤C := by
  obtain ⟨K,hK,herr⟩:=primeLogHarmonic_error
  refine ⟨2*K,by linarith,?_⟩
  intro X hX
  have hX':(2:ℝ)≤(X:ℝ):=by exact_mod_cast (show 2≤X by omega)
  have hs:=sqrt_cutoff_lower hX
  have hlog:=Real.log_sqrt (by positivity : 0≤(X:ℝ))
  have he :
      (∑ p∈largePrimes X,Real.log (p:ℝ)/(p:ℝ))-Real.log (X:ℝ)/2 =
        (primeLogHarmonic (X:ℝ)-Real.log (X:ℝ))-
        (primeLogHarmonic (Real.sqrt (X:ℝ))-Real.log (Real.sqrt (X:ℝ))) := by
    rw [primeWindow_log_reciprocal]
    linarith
  rw [he]
  exact (abs_sub _ _).trans (by linarith [add_le_add (herr _ hX') (herr _ hs)])

end Erdos1189
