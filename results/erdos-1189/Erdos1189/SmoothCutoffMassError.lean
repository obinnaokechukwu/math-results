module
public import Erdos1189.SmoothCutoffMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem primeListInterval_log_reciprocal_error :
    ∃ C:ℝ,0≤C∧∀ a b:ℝ,2≤a→a≤b→
      |(∑ p∈primeListInterval a b,Real.log (p:ℝ)/(p:ℝ))-(Real.log b-Real.log a)|≤C := by
  obtain ⟨K,hK,herr⟩:=primeLogHarmonic_error
  refine ⟨2*K,by linarith,?_⟩
  intro a b ha hab
  have hsub:Nat.primesLE ⌊a⌋₊⊆Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_le_floor hab),(Nat.mem_primesLE.mp hp).2⟩
  have hSum := Finset.sum_sdiff (f:=fun p:ℕ=>Real.log (p:ℝ)/(p:ℝ)) hsub
  have hEq : (∑ p∈primeListInterval a b,Real.log (p:ℝ)/(p:ℝ))=primeLogHarmonic b-primeLogHarmonic a := by
    rw [primeLogHarmonic_eq_prime_sum,primeLogHarmonic_eq_prime_sum,prime_filter_eq_primesLE,prime_filter_eq_primesLE,primeListInterval]
    linarith
  rw [hEq,show primeLogHarmonic b-primeLogHarmonic a-(Real.log b-Real.log a)=
    (primeLogHarmonic b-Real.log b)-(primeLogHarmonic a-Real.log a) by ring]
  exact (abs_sub _ _).trans (by linarith [add_le_add (herr b (ha.trans hab)) (herr a ha)])

theorem smoothRemoved_mass_bounds (k : ℕ) (Z : ℝ) (hZ:0≤Z) :
    Real.log (k:ℝ)*(∑ p∈primeListInterval Z k,(p:ℝ)⁻¹)-
      (∑ p∈primeListInterval Z k,Real.log (p:ℝ)/(p:ℝ))≤∑ p∈primeListInterval Z k,cutoffHarmonic (k/p)/(p:ℝ) ∧
    (∑ p∈primeListInterval Z k,cutoffHarmonic (k/p)/(p:ℝ))≤
      Real.log (k:ℝ)*(∑ p∈primeListInterval Z k,(p:ℝ)⁻¹)-
      (∑ p∈primeListInterval Z k,Real.log (p:ℝ)/(p:ℝ)) + ∑ p∈primeListInterval Z k,(p:ℝ)⁻¹ := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro p hp
    obtain ⟨hpp,_,hpk⟩:=(primeListInterval_mem hZ (Nat.cast_nonneg k)).mp hp
    have hp0:0<(p:ℝ):=by exact_mod_cast hpp.pos
    calc
      _=(Real.log (k:ℝ)-Real.log (p:ℝ))/(p:ℝ) := by ring
      _≤_:=div_le_div_of_nonneg_right (cutoffHarmonic_div_bounds hpp.pos (by exact_mod_cast hpk)).1 hp0.le
  · apply sum_le_sum
    intro p hp
    obtain ⟨hpp,_,hpk⟩:=(primeListInterval_mem hZ (Nat.cast_nonneg k)).mp hp
    have hp0:0<(p:ℝ):=by exact_mod_cast hpp.pos
    calc
      _≤(1+Real.log (k:ℝ)-Real.log (p:ℝ))/(p:ℝ):=div_le_div_of_nonneg_right (cutoffHarmonic_div_bounds hpp.pos (by exact_mod_cast hpk)).2 hp0.le
      _=_:=by ring

/-- Uniform harmonic expansion for any actual Z between √k and k, including
both cutoffs in Proposition 10.1. -/
theorem smoothCutoff_mass_error :
    ∃ C:ℝ,0≤C∧∀ (k:ℕ) (Z:ℝ),4≤k→Real.sqrt (k:ℝ)≤Z→Z≤k→
    |reciprocalMass (smoothCutoffModuli k Z)-
      (2*Real.log (k:ℝ)-Real.log Z-(Real.log (k:ℝ))*Real.log (Real.log (k:ℝ)/Real.log Z))|≤C := by
  obtain ⟨K,hK,hrec⟩:=primeListInterval_reciprocal_error
  obtain ⟨J,hJ,hlog⟩:=primeListInterval_log_reciprocal_error
  let C:=3*K+J+1+Real.log 2+3*K/Real.log 4
  have hlog4:0<Real.log 4:=Real.log_pos (by norm_num)
  have hlog2:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro k Z hk hz hzk
  have hk4:(4:ℝ)≤k:=by exact_mod_cast hk
  have hk0:0<(k:ℝ):=by linarith
  have hS:2≤Real.sqrt (k:ℝ):=by
    have hs := Real.sqrt_le_sqrt hk4
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)] at hs
    exact hs
  have hZ:2≤Z:=hS.trans hz
  let A:=Real.log (k:ℝ)
  let B:=Real.log Z
  let L:=∑ p∈primeListInterval Z k,(p:ℝ)⁻¹
  let W:=∑ p∈primeListInterval Z k,Real.log (p:ℝ)/(p:ℝ)
  let M:=∑ p∈primeListInterval Z k,cutoffHarmonic (k/p)/(p:ℝ)
  have hA4:Real.log 4≤A:=Real.log_le_log (by norm_num) hk4
  have hA:0<A:=hlog4.trans_le hA4
  have hB:0<B:=Real.log_pos (by linarith)
  have hAB : A/2≤B := by
    have h:=Real.log_le_log (by positivity : 0<Real.sqrt (k:ℝ)) hz
    rw [Real.log_sqrt hk0.le] at h
    exact h
  have hBA : B≤A:=Real.log_le_log (by linarith) hzk
  have hE:=hrec Z (k:ℝ) hZ hzk
  have hW:=hlog Z (k:ℝ) hZ hzk
  change |L-(Real.log A-Real.log B)|≤K/B+K/A at hE
  change |W-(A-B)|≤J at hW
  have hArec : |A*L-A*Real.log (A/B)|≤3*K := by
    rw [←mul_sub,abs_mul,abs_of_pos hA,Real.log_div hA.ne' hB.ne']
    have h1 : K/B≤2*K/A := by
      apply (div_le_div_iff₀ hB hA).mpr
      nlinarith [mul_le_mul_of_nonneg_left hAB hK]
    calc
      _≤A*(K/B+K/A):=mul_le_mul_of_nonneg_left hE hA.le
      _≤A*(2*K/A+K/A):=mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hA.le
      _=3*K:=by field_simp;ring
  have hL : L≤Real.log 2+3*K/Real.log 4 := by
    have hratio : A/B≤2 := (div_le_iff₀ hB).mpr (by linarith)
    have hLog:=Real.log_le_log (div_pos hA hB) hratio
    have hE' := (abs_le.mp hArec).2
    have hC' : 3*K/A≤3*K/Real.log 4 := div_le_div_of_nonneg_left (by positivity) hlog4 hA4
    have hL' : L≤Real.log (A/B)+3*K/A:=by
      have hD : (L-Real.log (A/B))≤3*K/A := (le_div_iff₀ hA).mpr (by nlinarith)
      linarith
    linarith
  have hH:=cutoffHarmonic_real_bounds (show 1≤(k:ℝ) by linarith)
  rw [Nat.floor_natCast] at hH
  obtain ⟨hMlo,hMhi⟩:=smoothRemoved_mass_bounds k Z (by linarith)
  change A*L-W≤M at hMlo
  change M≤A*L-W+L at hMhi
  have hMass:=smoothCutoff_mass k Z (by omega) hz
  change reciprocalMass (smoothCutoffModuli k Z)=cutoffHarmonic k-1-M at hMass
  obtain ⟨hElo,hEhi⟩:=abs_le.mp hArec
  obtain ⟨hWlo,hWhi⟩:=abs_le.mp hW
  change |reciprocalMass (smoothCutoffModuli k Z)-(2*A-B-A*Real.log (A/B))|≤C
  rw [abs_le]
  unfold C
  constructor <;> linarith [hH.1,hH.2]

end Erdos1189
