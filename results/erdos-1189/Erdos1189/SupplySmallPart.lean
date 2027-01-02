module
public import Erdos1189.SupplyValuationLoss
public import Erdos1189.DivisorSupply
public import Erdos1189.RelaxedSmoothLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Actual small-prime part, literally the factorization prefix of the
integer. -/
def supplySmallPart (Y n:ℕ) : ℕ :=
  ∏ p∈Nat.primesLE Y,p^(n.factorization p)

theorem supplySmallPart_pos (Y n:ℕ) : 0<supplySmallPart Y n :=
  prod_pos (fun _p hp=>Nat.pow_pos (Nat.prime_of_mem_primesLE hp).pos)

theorem supplySmallPart_factorization (Y n p:ℕ) :
    (supplySmallPart Y n).factorization p=
      if p∈Nat.primesLE Y then n.factorization p else 0 := by
  classical
  unfold supplySmallPart
  rw [Nat.factorization_prod_apply (fun q hq=>pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero)]
  have he : (∑ q∈Nat.primesLE Y,(q^n.factorization q).factorization p)=
      ∑ q∈Nat.primesLE Y,if q=p then n.factorization q else 0 := by
    apply sum_congr rfl
    intro q hq
    rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primesLE hq),Finsupp.single_apply]
    simp [eq_comm]
  rw [he]
  by_cases hp:p∈Nat.primesLE Y
  · rw [ite_eq_left hp,sum_eq_single p]
    · simp
    · intro q hq he;simp [he]
    · intro hn; exact False.elim (hn hp)
  · rw [ite_eq_right hp]
    apply sum_eq_zero
    intro q hq
    have hn:q≠p:=fun he=>hp (he▸hq)
    simp [hn]

theorem supplySmallPart_dvd {Y n:ℕ} (hn:0<n) : supplySmallPart Y n∣n := by
  apply (Nat.factorization_le_iff_dvd (supplySmallPart_pos Y n).ne' hn.ne').mp
  intro p
  rw [supplySmallPart_factorization]
  split <;> omega

theorem supplySmallPart_log (Y n:ℕ) :
    Real.log (supplySmallPart Y n:ℝ)=∑ p∈Nat.primesLE Y,Real.log (p:ℝ)*(n.factorization p:ℝ) := by
  unfold supplySmallPart
  rw [Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro p hp
    rw [Nat.cast_pow,Real.log_pow,mul_comm]
  · intro p hp;exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

theorem basePeriod_eq_cutoffPeriod (Y:ℕ) :
    basePeriod Y=cutoffPeriod Y := by
  by_cases hY:1≤Y
  · have he:insert 1 (Icc 2 Y)=Icc 1 Y:=by ext n;simp;omega
    rw [basePeriod,cutoffPeriod,←he,commonPeriod,commonPeriod,lcm_insert]
    simp
  · have he:Y=0:=by omega
    subst Y
    rfl

theorem supplySmallPart_missing_power {Y n:ℕ} (hn:0<n) (h:¬supplySmallPart Y n∣basePeriod Y) :
    ∃ p∈Nat.primesLE Y,firstMissingPower Y p∣n := by
  rw [basePeriod_eq_cutoffPeriod] at h
  have hF:¬(supplySmallPart Y n).factorization≤(cutoffPeriod Y).factorization:=
    fun hh=>h ((Nat.factorization_le_iff_dvd (supplySmallPart_pos Y n).ne' (cutoffPeriod_pos Y).ne').mp hh)
  rw [Finsupp.le_def] at hF
  push Not at hF
  obtain ⟨p,hp⟩:=hF
  rw [supplySmallPart_factorization] at hp
  by_cases hP:p∈Nat.primesLE Y
  · rw [ite_eq_left hP] at hp
    exact ⟨p,hP,((Nat.prime_of_mem_primesLE hP).pow_dvd_iff_le_factorization hn.ne').mpr hp⟩
  · rw [ite_eq_right hP] at hp
    omega

/-- Loss from the actual small part exceeding its permitted size, in
both count and harmonic weight. This is the precise Markov step. -/
theorem supply_smallPart_excess (X Y:ℕ) (t:ℝ) (ht:0<t)
    (T:Finset ℕ) (hT:∀ n∈T,0<n∧n≤X∧t≤Real.log (supplySmallPart Y n:ℝ)) :
    (T.card:ℝ)≤(X:ℝ)/t*(∑ p∈Nat.primesLE Y,Real.log (p:ℝ)/((p:ℝ)-1)) ∧
    reciprocalMass T≤cutoffHarmonic X/t*(∑ p∈Nat.primesLE Y,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  have hCount:=supply_count_valuation X T (Nat.primesLE Y)
    (fun n hn=>⟨(hT n hn).1,(hT n hn).2.1⟩) (fun p hp=>Nat.prime_of_mem_primesLE hp)
  have hMass:=supply_mass_valuation X T (Nat.primesLE Y)
    (fun n hn=>⟨(hT n hn).1,(hT n hn).2.1⟩) (fun p hp=>Nat.prime_of_mem_primesLE hp)
  simp_rw [←supplySmallPart_log] at hCount hMass
  constructor
  · have hh:(T.card:ℝ)*t≤∑ n∈T,Real.log (supplySmallPart Y n:ℝ):=by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun n hn=>(hT n hn).2.2
    have hB:=hh.trans hCount
    have hC: (T.card:ℝ)≤ (X:ℝ)*(∑ p∈Nat.primesLE Y,Real.log (p:ℝ)/((p:ℝ)-1))/t :=
      (le_div_iff₀ ht).mpr hB
    exact hC.trans_eq (by ring)
  · have hh:reciprocalMass T*t≤∑ n∈T,1/(n:ℝ)*Real.log (supplySmallPart Y n:ℝ):=by
      unfold reciprocalMass
      rw [sum_mul]
      exact sum_le_sum fun n hn=>mul_le_mul_of_nonneg_left (hT n hn).2.2 (by positivity)
    have hB:=hh.trans hMass
    have hC:reciprocalMass T≤cutoffHarmonic X*(∑ p∈Nat.primesLE Y,Real.log (p:ℝ)/((p:ℝ)-1))/t:=
      (le_div_iff₀ ht).mpr hB
    exact hC.trans_eq (by ring)

end Erdos1189
