module
public import Erdos1189.PrimeWindow
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

theorem cutoffHarmonic_eq_harmonic (N:ℕ) :
    cutoffHarmonic N = (harmonic N:ℝ) := by
  simp only [cutoffHarmonic,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem cutoffHarmonic_real_bounds {y:ℝ} (hy:1≤y) :
    Real.log y≤cutoffHarmonic ⌊y⌋₊ ∧ cutoffHarmonic ⌊y⌋₊≤1+Real.log y := by
  rw [cutoffHarmonic_eq_harmonic]
  exact ⟨log_le_harmonic_floor y (by linarith),harmonic_floor_le_one_add_log y hy⟩

theorem cutoffHarmonic_div_bounds {X p:ℕ} (hp:0<p) (hpX:p≤X) :
    Real.log (X:ℝ)-Real.log (p:ℝ)≤cutoffHarmonic (X/p) ∧
      cutoffHarmonic (X/p)≤1+Real.log (X:ℝ)-Real.log (p:ℝ) := by
  have hp0:0<(p:ℝ):=by exact_mod_cast hp
  have hX0:0<(X:ℝ):=by exact_mod_cast hp.trans_le hpX
  have h : 1≤(X:ℝ)/(p:ℝ) := (le_div_iff₀ hp0).mpr (by simpa using (show (p:ℝ)≤(X:ℝ) by exact_mod_cast hpX))
  have hb:=cutoffHarmonic_real_bounds h
  rw [Nat.floor_div_natCast,Nat.floor_natCast,Real.log_div hX0.ne' hp0.ne'] at hb
  exact ⟨hb.1,by linarith [hb.2]⟩

/-- The exact reciprocal sum of the forbidden multiples differs from
log X times the prime reciprocal sum minus the log-weighted prime sum
by a nonnegative error at most the prime reciprocal sum. -/
theorem available_removed_mass_bounds (X:ℕ) :
    Real.log (X:ℝ)*(∑ p∈largePrimes X,(p:ℝ)⁻¹) -
      (∑ p∈largePrimes X,Real.log (p:ℝ)/(p:ℝ)) ≤
        ∑ p∈largePrimes X,cutoffHarmonic (X/p)/(p:ℝ) ∧
    (∑ p∈largePrimes X,cutoffHarmonic (X/p)/(p:ℝ)) ≤
      Real.log (X:ℝ)*(∑ p∈largePrimes X,(p:ℝ)⁻¹) -
        (∑ p∈largePrimes X,Real.log (p:ℝ)/(p:ℝ))+
        ∑ p∈largePrimes X,(p:ℝ)⁻¹ := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro p hp
    have hr:=mem_filter.mp hp
    have hp0:0<(p:ℝ):=by exact_mod_cast hr.2.1.pos
    have h:=div_le_div_of_nonneg_right (cutoffHarmonic_div_bounds hr.2.1.pos (mem_Icc.mp hr.1).2).1 hp0.le
    calc
      _ = (Real.log (X:ℝ)-Real.log (p:ℝ))/(p:ℝ) := by ring
      _ ≤ _ := h
  · apply sum_le_sum
    intro p hp
    have hr:=mem_filter.mp hp
    have hp0:0<(p:ℝ):=by exact_mod_cast hr.2.1.pos
    have h:=div_le_div_of_nonneg_right (cutoffHarmonic_div_bounds hr.2.1.pos (mem_Icc.mp hr.1).2).2 hp0.le
    calc
      _ ≤ (1+Real.log (X:ℝ)-Real.log (p:ℝ))/(p:ℝ) := h
      _ = _ := by ring

/-- The actual available reciprocal mass has the paper's constant
(3/2−log 2) multiplying log X, with a uniform bounded error. -/
theorem availableModuli_mass_error :
    ∃ C:ℝ,0≤C∧∀ X:ℕ,4≤X→
      |reciprocalMass (availableModuli X)-(3/2-Real.log 2)*Real.log (X:ℝ)|≤C := by
  obtain ⟨K,hK,hprime⟩:=primeWindow_reciprocal_error
  obtain ⟨J,hJ,hweight⟩:=primeWindow_log_reciprocal_error
  let C:=K+J+1+Real.log 2+K/Real.log 4
  have hlog4:0<Real.log 4:=Real.log_pos (by norm_num)
  have hlog2:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro X hX
  have hX4: (4:ℝ)≤(X:ℝ) := by exact_mod_cast hX
  have hX1:1≤X:=by omega
  have hX1R:1≤(X:ℝ):=by exact_mod_cast hX1
  let L:=∑ p∈largePrimes X,(p:ℝ)⁻¹
  let W:=∑ p∈largePrimes X,Real.log (p:ℝ)/(p:ℝ)
  let A:=Real.log (X:ℝ)
  let M:=∑ p∈largePrimes X,cutoffHarmonic (X/p)/(p:ℝ)
  have hA4:Real.log 4≤A:=Real.log_le_log (by norm_num) hX4
  have hA:0<A:=hlog4.trans_le hA4
  have hE:=hprime X hX
  change |L-Real.log 2|≤K/A at hE
  have hW:=hweight X hX
  change |W-A/2|≤J at hW
  have hE' : |A*L-A*Real.log 2|≤K := by
    rw [←mul_sub,abs_mul,abs_of_pos hA]
    calc
      _ ≤ A*(K/A) := mul_le_mul_of_nonneg_left hE hA.le
      _ = K := by field_simp
  have hL : L≤Real.log 2+K/Real.log 4 := by
    have hdiv:=div_le_div_of_nonneg_left hK hlog4 hA4
    have h:= (abs_le.mp hE).2
    linarith
  have hH:=cutoffHarmonic_real_bounds hX1R
  rw [Nat.floor_natCast] at hH
  obtain ⟨hMlo,hMhi⟩:=available_removed_mass_bounds X
  change A*L-W≤M at hMlo
  change M≤A*L-W+L at hMhi
  have hmass:=availableModuli_mass hX1
  change reciprocalMass (availableModuli X)=cutoffHarmonic X-1-M at hmass
  obtain ⟨hElo,hEhi⟩:=abs_le.mp hE'
  obtain ⟨hWlo,hWhi⟩:=abs_le.mp hW
  change |reciprocalMass (availableModuli X)-(3/2-Real.log 2)*A|≤C
  rw [abs_le]
  unfold C
  constructor <;> linarith [hH.1,hH.2]

end Erdos1189
