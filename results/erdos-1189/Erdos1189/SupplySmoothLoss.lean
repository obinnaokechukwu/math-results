module
public import Erdos1189.SupplySmallPart
public import Erdos1189.AreaPrimeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

theorem supply_primeLog_cost_bound :
    ∃ C:ℝ,0≤C∧∀ y:ℝ,2≤y→
      (∑ p∈Nat.primesLE ⌊y⌋₊,Real.log (p:ℝ)/((p:ℝ)-1))≤2*(Real.log y+C) := by
  obtain ⟨K,hK,hM⟩:=primeLogHarmonic_error
  refine ⟨K,hK,?_⟩
  intro y hy
  have hs:= (abs_le.mp (hM y hy)).2
  rw [primeLogHarmonic_eq_prime_sum,prime_filter_eq_primesLE] at hs
  calc
    _ ≤ ∑ p∈Nat.primesLE ⌊y⌋₊,2*(Real.log (p:ℝ)/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have h2:(2:ℝ)≤p:=by exact_mod_cast Nat.two_le_of_mem_primesLE hp
      have hp0:0<(p:ℝ):=by linarith
      have h1:0<(p:ℝ)-1:=by linarith
      have hlog:0≤Real.log (p:ℝ):=Real.log_natCast_nonneg p
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ h1 hp0).mpr
      nlinarith [mul_nonneg hlog (show 0≤(p:ℝ)-2 by linarith)]
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (by norm_num)

theorem supplySmallPart_eq_smooth {Y n:ℕ} (hn:0<n) (h:n.primeFactors⊆Nat.primesLE Y) :
    supplySmallPart Y n=n := by
  unfold supplySmallPart
  calc
    _ = ∏ p∈n.primeFactors,p^n.factorization p := by
      symm
      apply prod_subset h
      intro p hp hn
      have h0:n.factorization p=0:=Finsupp.notMem_support_iff.mp hn
      simp [h0]
    _ = _ := Nat.prod_factorization_pow_eq_self hn.ne'

/-- Loss of having no prime above the small/large separator y.
The count proof uses actual log valuations; the weight proof uses the
actual finite Euler product. Uniform constants suffice for the
manuscript's parameter hierarchy. -/
theorem supply_smooth_loss :
    ∃ C K:ℝ,0<C∧0≤K∧∀ X:ℕ,4≤X→∀ y:ℝ,2≤y→∀ T:Finset ℕ,
      (∀ n∈T,0<n∧n≤X∧n.primeFactors⊆Nat.primesLE ⌊y⌋₊) →
      (T.card:ℝ)≤Real.sqrt (X:ℝ)+4*(X:ℝ)/Real.log (X:ℝ)*(Real.log y+K) ∧
      reciprocalMass T≤C*Real.log y := by
  obtain ⟨C,hC,hEuler⟩:=primeEulerProduct_upper
  obtain ⟨K,hK,hLog⟩:=supply_primeLog_cost_bound
  refine ⟨C,K,hC,hK,?_⟩
  intro X hX y hy T hT
  let A:Finset ℕ:=T.filter (fun n:ℕ=>(n:ℝ)<Real.sqrt (X:ℝ))
  let B:Finset ℕ:=T.filter (fun n:ℕ=>¬(n:ℝ)<Real.sqrt (X:ℝ))
  have hX0:0<(X:ℝ):=by exact_mod_cast (show 0<X by omega)
  have hLX:0<Real.log (X:ℝ):=Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hs:0<Real.sqrt (X:ℝ):=Real.sqrt_pos.2 hX0
  have hA:(A.card:ℝ)≤Real.sqrt (X:ℝ):=by
    have hsub:A⊆Icc 1 ⌊Real.sqrt (X:ℝ)⌋₊:=by
      intro n hn
      have hh:=mem_filter.mp hn
      exact mem_Icc.mpr ⟨(hT n hh.1).1,(Nat.le_floor_iff hs.le).mpr hh.2.le⟩
    have h:=card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel_right] at h
    exact (show (A.card:ℝ)≤(⌊Real.sqrt (X:ℝ)⌋₊:ℕ) by exact_mod_cast h).trans (Nat.floor_le hs.le)
  have hB : ∀ n∈B,0<n∧n≤X∧Real.log (X:ℝ)/2≤Real.log (supplySmallPart ⌊y⌋₊ n:ℝ) := by
    intro n hn
    have hh:=mem_filter.mp hn
    have hN:=hT n hh.1
    refine ⟨hN.1,hN.2.1,?_⟩
    rw [supplySmallPart_eq_smooth hN.1 hN.2.2]
    have hlog:=Real.log_le_log hs (le_of_not_gt hh.2)
    rwa [Real.log_sqrt hX0.le] at hlog
  have hBc:=(supply_smallPart_excess X ⌊y⌋₊ (Real.log (X:ℝ)/2) (by positivity) B hB).1
  have hB' : (B.card:ℝ)≤4*(X:ℝ)/Real.log (X:ℝ)*(Real.log y+K):=by
    have hh:=mul_le_mul_of_nonneg_left (hLog y hy)
      (show 0≤(X:ℝ)/(Real.log (X:ℝ)/2) by positivity)
    refine hBc.trans (hh.trans_eq ?_)
    ring
  have hAB:A.card+B.card=T.card:=card_filter_add_card_filter_not _
  have hAB':(A.card:ℝ)+(B.card:ℝ)=(T.card:ℝ):=by exact_mod_cast hAB
  exact ⟨by linarith,(smooth_roster_mass_le_euler X y T hT).trans (hEuler y hy)⟩

/-- First missing powers of the small prime part cost at most π(Y)/Y
in either normalized measure, with the same actual base lcm. -/
theorem supply_missing_smallPart_loss (X Y:ℕ) (hY:0<Y) (T:Finset ℕ)
    (hT:∀ n∈T,0<n∧n≤X∧¬supplySmallPart Y n∣basePeriod Y) :
    (T.card:ℝ)≤(X:ℝ)*(Nat.primesLE Y).card/(Y:ℝ)∧
    reciprocalMass T≤cutoffHarmonic X*(Nat.primesLE Y).card/(Y:ℝ) := by
  classical
  let P:=Nat.primesLE Y
  let B:=P.biUnion (fun p=>largeMultiples X (firstMissingPower Y p))
  have hsub:T⊆B:=by
    intro n hn
    have hN:=hT n hn
    obtain ⟨p,hp,hd⟩:=supplySmallPart_missing_power hN.1 hN.2.2
    have hp0:0<firstMissingPower Y p:=(Nat.zero_le Y).trans_lt (firstMissingPower_gt Y p (Nat.prime_of_mem_primesLE hp))
    exact mem_biUnion.mpr ⟨p,hp,(mem_largeMultiples hp0).mpr ⟨hN.1,hN.2.1,hd⟩⟩
  have hF (p:ℕ) (hp:p∈P): (Y:ℝ)<firstMissingPower Y p:=by
    exact_mod_cast firstMissingPower_gt Y p (Nat.prime_of_mem_primesLE hp)
  have hY0:0<(Y:ℝ):=by exact_mod_cast hY
  constructor
  · have hc:T.card≤∑ p∈P,(largeMultiples X (firstMissingPower Y p)).card:=
      (card_le_card hsub).trans card_biUnion_le
    have hcR:(T.card:ℝ)≤∑ p∈P,((largeMultiples X (firstMissingPower Y p)).card:ℝ):=by exact_mod_cast hc
    calc
      _ ≤ ∑ p∈P,(X:ℝ)/(Y:ℝ) := hcR.trans (sum_le_sum (fun p hp=>
        (largeMultiples_card_real (show 0<firstMissingPower Y p by exact_mod_cast hY0.trans (hF p hp))).trans
          (div_le_div_of_nonneg_left (by positivity) hY0 (hF p hp).le)))
      _ = _ := by simp [P,nsmul_eq_mul];ring
  · have hM:reciprocalMass T≤∑ p∈P,reciprocalMass (largeMultiples X (firstMissingPower Y p)):=
      (reciprocalMass_mono hsub).trans (reciprocalMass_biUnion_le _ _)
    calc
      _ ≤ ∑ p∈P,cutoffHarmonic X/(Y:ℝ) := hM.trans (sum_le_sum (fun p hp=>
        (largeMultiples_mass_upper (show 0<firstMissingPower Y p by exact_mod_cast hY0.trans (hF p hp))).trans
          (div_le_div_of_nonneg_left (sum_nonneg fun _ _=>by positivity) hY0 (hF p hp).le)))
      _ = _ := by simp [P,nsmul_eq_mul];ring

end Erdos1189
