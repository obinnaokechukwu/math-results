module
public import Erdos1189.SlackDiscard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem slack_first_charge_bound (N:ℕ) (D Y:ℝ) (hD:0<D) (hY:Real.sqrt D≤Y) :
    (∑ p∈N.primeFactors,slackFirstCharge D Y p)≤1+primeReciprocalHarmonic Y := by
  classical
  let A:=N.primeFactors.filter (fun p:ℕ=>(p:ℝ)≤Real.sqrt D)
  let B:=N.primeFactors.filter (fun p:ℕ=>Real.sqrt D<(p:ℝ)∧(p:ℝ)≤Y)
  let X:=⌊Real.sqrt D⌋₊
  have hA : A⊆Icc 1 X := by
    intro p hp
    have hp':=mem_filter.mp hp
    have hpr:=Nat.prime_of_mem_primeFactors hp'.1
    exact mem_Icc.mpr ⟨hpr.one_le,(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hp'.2⟩
  have hX : (X:ℝ)^2≤D:=by
    have hx:(X:ℝ)≤Real.sqrt D:=Nat.floor_le (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg X) hx 2).trans_eq (Real.sq_sqrt hD.le)
  have hLow : (∑ p∈A,((p:ℝ)-1)/D)≤1 := by
    rw [←sum_div]
    apply (div_le_iff₀ hD).mpr
    rw [one_mul]
    calc
      _≤∑ _p∈A,(X:ℝ):=sum_le_sum (fun p hp=>by
        have h:(p:ℝ)≤X:=by exact_mod_cast (mem_Icc.mp (hA hp)).2
        linarith)
      _=(A.card:ℝ)*X:=by simp [nsmul_eq_mul]
      _≤(X:ℝ)^2:=by
        have hc:A.card≤X:=by
          simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hA
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg X)
      _≤D:=hX
  have hB:B⊆Nat.primesLE ⌊Y⌋₊:=by
    intro p hp
    have hh:=mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff ((Real.sqrt_nonneg _).trans hY)).mpr hh.2.2,Nat.prime_of_mem_primeFactors hh.1⟩
  have hHigh:(∑ p∈B,(p:ℝ)⁻¹)≤primeReciprocalHarmonic Y := by
    unfold primeReciprocalHarmonic
    have hh : Nat.primesLE ⌊Y⌋₊ = (Icc 0 ⌊Y⌋₊).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE,mem_filter,mem_Icc,Nat.zero_le,true_and]
    rw [←hh]
    exact sum_le_sum_of_subset_of_nonneg hB (fun p hp _=>by positivity)
  have hEq:(∑ p∈N.primeFactors,slackFirstCharge D Y p)=
      (∑ p∈A,((p:ℝ)-1)/D)+∑ p∈B,(p:ℝ)⁻¹:=by
    unfold A B
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hlo : (p:ℝ)≤Real.sqrt D
    · have hn : ¬(Real.sqrt D<(p:ℝ) ∧ (p:ℝ)≤Y) := fun h=>not_lt_of_ge hlo h.1
      simp [slackFirstCharge,hlo,hn]
    · have hl : Real.sqrt D<(p:ℝ):=lt_of_not_ge hlo
      by_cases hhi : (p:ℝ)≤Y
      · simp [slackFirstCharge,hlo,hl,hhi]
      · simp [slackFirstCharge,hlo,hl,hhi]
  linarith

theorem slack_residual_bound (S:Finset ℕ) (hI:Irreducible S) (D:ℕ) (Y:ℝ) (hD:0<D)
    (hd:S.card-primePowerCost (commonPeriod S)≤D) (hY:Real.sqrt (D:ℝ)≤Y) :
    reciprocalMass (slackResidual S D Y)≤2+primeReciprocalHarmonic Y+∑' p:ℕ,tightPrimeTail p := by
  classical
  let N:=commonPeriod S
  let R:=slackResidual S D Y
  obtain ⟨M⟩:=actual_slack_matching S hI
  have hRS:R⊆S:=filter_subset _ _
  have hR:∀ n∈R,(D:ℝ)≤n:=fun n hn=>by exact_mod_cast (mem_filter.mp hn).2.1.le
  have hdR : ((S.card-primePowerCost N:ℕ):ℝ)≤D:=by exact_mod_cast hd
  have hMass:=residual_mass_matching hRS M (D:ℝ) (by exact_mod_cast hD) hR hdR
  have hBlock:∀ i:Digit N,reciprocalMass (R∩M.block i)≤slackDigitCharge (D:ℝ) Y (digitAlphabet N i) (digitLevel N i) := by
    intro i
    apply slack_digit_block_bound hI M (D:ℝ) Y (by exact_mod_cast hD) hY hR
    · intro n hn p hp hpn
      have hn0:n≠0:=by have h:=hI.1.1 n (hRS hn);omega
      exact (mem_filter.mp hn).2.2.2.1 p (hp.mem_primeFactors hpn hn0)
    · intro n hn p hp hpn hlarge
      have hn0:n≠0:=by have h:=hI.1.1 n (hRS hn);omega
      have hs: p^2<n:=(mem_filter.mp hn).2.2.2.2 p (hp.mem_primeFactors hpn hn0) hlarge
      exact_mod_cast hs.le
  have hB:(∑ i:Digit N,reciprocalMass (R∩M.block i))≤∑ i:Digit N,slackDigitCharge (D:ℝ) Y (digitAlphabet N i) (digitLevel N i):=sum_le_sum fun i _=>hBlock i
  rw [actual_digit_sum_eq] at hB
  have hP : (∑ p∈N.primeFactors,∑ j∈Icc 1 (N.factorization p),slackDigitCharge (D:ℝ) Y p j)≤
      (∑ p∈N.primeFactors,slackFirstCharge (D:ℝ) Y p)+∑ p∈N.primeFactors,tightPrimeTail p := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpr:=Nat.prime_of_mem_primeFactors hp
    have hN: N≠0 := (period_pos hI.1.1).ne'
    exact slack_per_prime_bound _ _ p _ hpr.two_le (hpr.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp))
  have hFirst:=slack_first_charge_bound N (D:ℝ) Y (by exact_mod_cast hD) hY
  have hTail: (∑ p∈N.primeFactors,tightPrimeTail p)≤∑' p:ℕ,tightPrimeTail p:=
    Summable.sum_le_tsum _ (fun p _=>tightPrimeTail_nonneg p) tightPrimeTail_summable
  linarith

end Erdos1189
