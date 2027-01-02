module
public import Erdos1189.MertensReciprocal
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

/-- The actual primes in the real interval (a,b], with natural floors. -/
noncomputable def primeListInterval (a b:ℝ) : Finset ℕ :=
  Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊

theorem primeListInterval_mem {a b:ℝ} (ha:0≤a) (hb:0≤b) {p:ℕ} :
    p∈primeListInterval a b ↔ p.Prime ∧ a<(p:ℝ) ∧ (p:ℝ)≤b := by
  rw [primeListInterval,mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
    Nat.le_floor_iff hb,Nat.le_floor_iff ha]
  constructor
  · rintro ⟨⟨hpB,hpp⟩,hlo⟩
    exact ⟨hpp,lt_of_not_ge fun h=>hlo ⟨h,hpp⟩,hpB⟩
  · rintro ⟨hpp,haP,hpB⟩
    exact ⟨⟨hpB,hpp⟩,fun h=>not_le_of_gt haP h.1⟩

theorem primeListInterval_reciprocal {a b:ℝ} (hab:a≤b) :
    (∑ p∈primeListInterval a b,(p:ℝ)⁻¹)=
      primeReciprocalHarmonic b-primeReciprocalHarmonic a := by
  have he (N:ℕ) : (Icc 0 N).filter Nat.Prime=Nat.primesLE N := by
    ext p
    simp only [mem_filter,mem_Icc,Nat.zero_le,true_and,Nat.mem_primesLE]
  have hsub:Nat.primesLE ⌊a⌋₊⊆Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_le_floor hab),(Nat.mem_primesLE.mp hp).2⟩
  have h:=Finset.sum_sdiff (f:=fun p:ℕ=>(p:ℝ)⁻¹) hsub
  unfold primeListInterval primeReciprocalHarmonic
  rw [he,he]
  linarith

/-- Two actual real-cutoff reciprocal sums have the same constant;
subtracting them gives a literal reciprocal estimate for (a,b]. -/
theorem primeListInterval_reciprocal_error :
    ∃ C:ℝ,0≤C∧∀ a b:ℝ,2≤a→a≤b→
      |(∑ p∈primeListInterval a b,(p:ℝ)⁻¹)-
        (Real.log (Real.log b)-Real.log (Real.log a))|
          ≤ C/Real.log a+C/Real.log b := by
  obtain ⟨C,hC,hM⟩:=primeReciprocalHarmonic_error
  refine ⟨C,hC,?_⟩
  intro a b ha hab
  have hb:=ha.trans hab
  have he :
      (∑ p∈primeListInterval a b,(p:ℝ)⁻¹)-
        (Real.log (Real.log b)-Real.log (Real.log a)) =
        (primeReciprocalHarmonic b-Real.log (Real.log b)-mertensReciprocalConstant)-
        (primeReciprocalHarmonic a-Real.log (Real.log a)-mertensReciprocalConstant) := by
    rw [primeListInterval_reciprocal hab]
    ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [add_le_add (hM b hb) (hM a ha)])

/-- Quantitative reciprocal mass of the actual power interval
(x^a,x^b], used by the divisor-supply proof. -/
theorem primePowerInterval_reciprocal_error :
    ∃ C:ℝ,0≤C∧∀ a b x:ℝ,0<a→a≤b→1<x→2≤x^a→
      |(∑ p∈primeListInterval (x^a) (x^b),(p:ℝ)⁻¹)-Real.log (b/a)|
        ≤ C/(a*Real.log x)+C/(b*Real.log x) := by
  obtain ⟨C,hC,hM⟩:=primeListInterval_reciprocal_error
  refine ⟨C,hC,?_⟩
  intro a b x ha hab hx hxa
  have hb:=ha.trans_le hab
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hxab:x^a≤x^b:=Real.rpow_le_rpow_of_exponent_le hx.le hab
  have hla:Real.log (x^a)=a*Real.log x:=by rw [Real.log_rpow hx0]
  have hlb:Real.log (x^b)=b*Real.log x:=by rw [Real.log_rpow hx0]
  have hlog :
      Real.log (Real.log (x^b))-Real.log (Real.log (x^a))=Real.log (b/a) := by
    rw [hla,hlb,Real.log_mul hb.ne' hl.ne',Real.log_mul ha.ne' hl.ne',
      Real.log_div hb.ne' ha.ne']
    ring
  have h:=hM (x^a) (x^b) hxa hxab
  rw [hlog,hla,hlb] at h
  exact h

end Erdos1189
