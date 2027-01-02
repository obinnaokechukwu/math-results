module
public import Erdos1189.CutoffScaledCost
public import Erdos1189.RelaxedNonempty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- Actual scale inequalities for both the upper cutoff Y and the floor of Y/2. -/
theorem reciprocalScale_cutoffs_eventually : ∀ᶠ k:ℕ in atTop,
    4≤k ∧ 1≤Real.log (k:ℝ) ∧ 4≤reciprocalScale (k:ℝ) ∧
    Real.sqrt (k:ℝ)≤(⌊reciprocalScale (k:ℝ)/2⌋₊:ℝ) ∧
    reciprocalScale (k:ℝ)/4≤(⌊reciprocalScale (k:ℝ)/2⌋₊:ℝ) ∧
    (⌊reciprocalScale (k:ℝ)/2⌋₊:ℝ)≤reciprocalScale (k:ℝ)/2 ∧ reciprocalScale (k:ℝ)≤k := by
  have ht : Tendsto (fun k:ℕ=>Real.log (k:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (fun k:ℕ=>reciprocalScale (k:ℝ)) atTop atTop:=reciprocalScale_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually_ge_atTop (16:ℝ),hY.eventually_ge_atTop (4:ℝ)] with k hk hL hY
  have hk0 : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hlog : Real.log (k:ℝ)≤k:=(Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hYeq : reciprocalScale (k:ℝ)=Real.sqrt (k:ℝ)*Real.sqrt (Real.log (k:ℝ)):=Real.sqrt_mul hk0.le _
  have hLS : 4≤Real.sqrt (Real.log (k:ℝ)):=by
    have hh:=Real.sqrt_le_sqrt hL
    rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)] at hh
    exact hh
  have hS : Real.sqrt (k:ℝ)≤reciprocalScale (k:ℝ)/4:=by
    rw [hYeq]
    nlinarith [mul_le_mul_of_nonneg_left hLS (Real.sqrt_nonneg (k:ℝ))]
  have hfloorHi : (⌊reciprocalScale (k:ℝ)/2⌋₊:ℝ)≤reciprocalScale (k:ℝ)/2:=Nat.floor_le (by linarith)
  have hfloorLo : reciprocalScale (k:ℝ)/4≤(⌊reciprocalScale (k:ℝ)/2⌋₊:ℝ) := by
    have hh:=Nat.lt_floor_add_one (reciprocalScale (k:ℝ)/2)
    linarith
  refine ⟨hk,by linarith,hY,hS.trans hfloorLo,hfloorLo,hfloorHi,?_⟩
  unfold reciprocalScale
  exact (Real.sqrt_le_left hk0.le).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog hk0.le])

theorem two_pow_three_divisors_card (e:ℕ) : (nontrivialDivisors (2^e*3)).card=2*(e+1)-1 := by
  have hc:=Nat.Coprime.pow_left e (by decide:Nat.Coprime 2 3)
  have hN:(2:ℕ)^e*3≠0:=mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)
  rw [nontrivialDivisors_eq_erase,Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hN),hc.card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two,Nat.prime_three.divisors]
  simp
  omega

/-- The actual lower candidate is the cutoff lcm at floor(Y/2) filled to
exact cost with powers of two; it has enough distinct divisors without
assuming the original covering classification. -/
theorem relaxed_lower_candidate_eventually : ∀ᶠ k:ℕ in atTop,
    let X:=⌊reciprocalScale (k:ℝ)/2⌋₊
    ∃ N∈relaxedPeriods k, cutoffPeriod X∣N := by
  have hRatio:=cutoffCost_scaled_ratio (1/2) (by norm_num)
  norm_num at hRatio
  have hSmall := hRatio.eventually (gt_mem_nhds (by norm_num : (1/4:ℝ)<1/3))
  filter_upwards [reciprocalScale_cutoffs_eventually,hSmall,eventually_ge_atTop (12:ℕ)] with k hSc hSmall hk
  let X:=⌊reciprocalScale (k:ℝ)/2⌋₊
  have hEq : (1/2:ℝ)*reciprocalScale (k:ℝ)=reciprocalScale (k:ℝ)/2:=by ring
  rw [hEq] at hSmall
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hFreal : (primePowerCost (cutoffPeriod X):ℝ)<(k:ℝ)/3 := by
    have h:= (div_lt_iff₀ hk0).mp hSmall
    linarith
  have hF : 3*primePowerCost (cutoffPeriod X)≤k := by exact_mod_cast (show 3*(primePowerCost (cutoffPeriod X):ℝ)≤(k:ℝ) by linarith)
  let e:=k-1-primePowerCost (cutoffPeriod X)
  let N:=cutoffPeriod X*2^e
  have hL:=cutoffPeriod_pos X
  have hN:N≠0:=mul_ne_zero (Nat.ne_of_gt hL) (pow_ne_zero _ (by decide))
  have hX:3≤X:=by
    obtain ⟨_,_,_,hx,_,_,_⟩:=hSc
    have h3: (3:ℝ)≤Real.sqrt (k:ℝ):=by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      exact_mod_cast (show 9≤k by omega)
    exact_mod_cast h3.trans hx
  have hWN : 2^e*3∣N := by
    have h3:=dvd_cutoffPeriod (by decide:0<3) hX
    have hh:=Nat.mul_dvd_mul (dvd_rfl:2^e∣2^e) h3
    simpa only [Nat.mul_comm] using hh
  have hMany : k≤(nontrivialDivisors N).card := by
    have hc:=Finset.card_le_card (nontrivialDivisors_subset_of_dvd hN hWN)
    rw [two_pow_three_divisors_card] at hc
    dsimp only [e] at hc
    omega
  have hCost : primePowerCost N=k-1:=by
    rw [show primePowerCost N=primePowerCost (cutoffPeriod X)+e from primePowerCost_mul_two_pow (Nat.ne_of_gt hL) e]
    dsimp only [e]
    omega
  exact ⟨N,mem_relaxedPeriods.mpr ⟨hN,hCost,hMany⟩,dvd_mul_right _ _⟩

end Erdos1189
