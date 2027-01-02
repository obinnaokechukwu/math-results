module
public import Erdos1189.SlackResidualMass
public import Erdos1189.RelaxedCandidateScale
public import Erdos1189.SmoothCutoffMassError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

theorem prime_reciprocal_upper_uniform :
    ∃ C:ℝ,0≤C∧∀ x:ℝ,2≤x→primeReciprocalHarmonic x≤Real.log (Real.log x)+C := by
  obtain ⟨K,hK,hErr⟩:=primeReciprocalHarmonic_error
  refine ⟨|mertensReciprocalConstant|+K/Real.log 2,by positivity,?_⟩
  intro x hx
  have h:= (abs_le.mp (hErr x hx)).2
  have hLog:Real.log 2≤Real.log x:=Real.log_le_log (by norm_num) hx
  have hPos:0<Real.log 2:=Real.log_pos (by norm_num)
  have hDiv:=div_le_div_of_nonneg_left hK hPos hLog
  linarith [le_abs_self mertensReciprocalConstant]

theorem prime_interval_harmonic_upper :
    ∃ C:ℝ,0≤C∧∀ a b:ℝ,2≤a→a≤b→
      (∑ p∈primeListInterval a b,cutoffHarmonic p/(p:ℝ))≤
      Real.log b-Real.log a+primeReciprocalHarmonic b+C := by
  obtain ⟨C,hC,hErr⟩:=primeListInterval_log_reciprocal_error
  refine ⟨C,hC,?_⟩
  intro a b ha hab
  have ha0:0≤a:=by linarith
  have hb0:0≤b:=by linarith
  have hTerm : (∑ p∈primeListInterval a b,cutoffHarmonic p/(p:ℝ))≤
      (∑ p∈primeListInterval a b,Real.log (p:ℝ)/(p:ℝ))+
      ∑ p∈primeListInterval a b,(p:ℝ)⁻¹ := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpr:=((primeListInterval_mem ha0 hb0).mp hp).1
    have hpR:1≤(p:ℝ):=by exact_mod_cast hpr.one_le
    have hh:cutoffHarmonic p≤1+Real.log (p:ℝ):=by
      simpa only [Nat.floor_natCast] using (cutoffHarmonic_real_bounds hpR).2
    calc
      _≤(1+Real.log (p:ℝ))/(p:ℝ):=div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
      _=_:=by rw [add_div,one_div,add_comm]
  have hrec : (∑ p∈primeListInterval a b,(p:ℝ)⁻¹)≤primeReciprocalHarmonic b := by
    rw [primeListInterval_reciprocal hab]
    exact sub_le_self _ (by unfold primeReciprocalHarmonic;positivity)
  linarith [(abs_le.mp (hErr a b ha hab)).2]

/-- Literal uniform Proposition 10.3 on all sufficiently large cardinalities,
with a single constant independent of the irreducible set. -/
theorem slack_reciprocal_uniform :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,∀ S:Finset ℕ,Irreducible S→S.card=k→
      (reciprocalWeight S:ℝ)≤Real.log (k:ℝ)/2+(1-Real.log 2)*
        Real.log ((k-primePowerCost (commonPeriod S):ℕ):ℝ)+C*Real.log (Real.log (k:ℝ)) := by
  obtain ⟨A,hA,hAv⟩:=availableModuli_mass_error
  obtain ⟨B,hB,hPr⟩:=prime_reciprocal_upper_uniform
  obtain ⟨E,hE,hInt⟩:=prime_interval_harmonic_upper
  let T:=∑' p:ℕ,tightPrimeTail p
  have hT:0≤T:=tsum_nonneg tightPrimeTail_nonneg
  let c:=1-Real.log 2
  have hc:0≤c:=by unfold c;linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
  let K:=7+A+2*B+E+T+c*Real.log 4
  have hK:0≤K:=by unfold K;positivity
  refine ⟨K+3,by linarith,?_⟩
  have hLogTop:Tendsto (fun k:ℕ=>Real.log (Real.log (k:ℝ))) atTop atTop:=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [reciprocalScale_cutoffs_eventually,hLogTop.eventually_ge_atTop (1:ℝ)] with k hs hLL
  intro S hI hCard
  obtain ⟨hk,hL,hY,_,_,_,hYk⟩:=hs
  let d:=k-primePowerCost (commonPeriod S)
  let D:=max 4 d
  let Y:=reciprocalScale (k:ℝ)
  have hcost:=irreducible_primePowerCost S hI
  rw [hCard] at hcost
  have hd:0<d:=by dsimp [d];omega
  have hdk:d≤k:=Nat.sub_le _ _
  have hD:D≤k:=max_le hk hdk
  have hD4:4≤D:=le_max_left _ _
  have hdD:d≤D:=le_max_right _ _
  have hkR:(4:ℝ)≤k:=by exact_mod_cast hk
  have hDR:(4:ℝ)≤D:=by exact_mod_cast hD4
  have hlog:0<Real.log (k:ℝ):=by linarith
  have hYsq:Y^2=(k:ℝ)*Real.log (k:ℝ):=Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog.le)
  have hYsqrt:Real.sqrt (k:ℝ)≤Y:=by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hL)]
  have hDy:Real.sqrt (D:ℝ)≤Y:=(Real.sqrt_le_sqrt (by exact_mod_cast hD)).trans hYsqrt
  have hSqD:2≤Real.sqrt (D:ℝ):=by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hDisc:=slack_discard_bound S hI D Y (by rwa [hCard]) (by rwa [hCard]) (by rwa [hCard])
  have hRes:=slack_residual_bound S hI D Y (by omega) (by rw [hCard];exact hdD) hDy
  have hAvail:reciprocalMass (availableModuli D)≤(3/2-Real.log 2)*Real.log (D:ℝ)+A:=by linarith [(abs_le.mp (hAv D hD4)).2]
  have hPrime:=hPr Y (by linarith)
  have hInt' := hInt (Real.sqrt (D:ℝ)) Y hSqD hDy
  have hLogY:Real.log Y=(Real.log (k:ℝ)+Real.log (Real.log (k:ℝ)))/2:=by
    unfold Y reciprocalScale
    rw [Real.log_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog.le),Real.log_mul (by positivity) hlog.ne']
  have hLogYk:Real.log Y≤Real.log (k:ℝ):=Real.log_le_log (by linarith) hYk
  have hLogLogY:Real.log (Real.log Y)≤Real.log (Real.log (k:ℝ)):=
    Real.log_le_log (Real.log_pos (by linarith)) hLogYk
  have hLogD:Real.log (Real.sqrt (D:ℝ))=Real.log (D:ℝ)/2:=Real.log_sqrt (Nat.cast_nonneg D)
  have hH := (cutoffHarmonic_real_bounds (by linarith:1≤(k:ℝ))).2
  rw [Nat.floor_natCast] at hH
  have hLarge:cutoffHarmonic k*(2/Real.log (k:ℝ))≤4:=by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hlog).mpr
    linarith
  have hDmul:D≤4*d:=max_le (by omega) (by omega)
  have hlogDd:Real.log (D:ℝ)≤Real.log (d:ℝ)+Real.log 4:=by
    have hh := Real.log_le_log (show 0<(D:ℝ) by linarith) (show (D:ℝ)≤4*(d:ℝ) by exact_mod_cast hDmul)
    rwa [Real.log_mul (by norm_num) (by exact_mod_cast (Nat.ne_of_gt hd)),add_comm] at hh
  have hCd:=mul_le_mul_of_nonneg_left hlogDd hc
  rw [hCard] at hDisc
  rw [reciprocalMass_eq_weight] at hDisc
  rw [hLogD] at hInt'
  change (reciprocalWeight S:ℝ)≤Real.log (k:ℝ)/2+c*Real.log (d:ℝ)+(K+3)*Real.log (Real.log (k:ℝ))
  have hScale:K+3*Real.log (Real.log (k:ℝ))≤(K+3)*Real.log (Real.log (k:ℝ)):=by nlinarith [mul_nonneg hK (sub_nonneg.mpr hLL)]
  unfold K c at hScale
  unfold c at hCd ⊢
  change reciprocalMass (slackResidual S D Y)≤2+primeReciprocalHarmonic Y+T at hRes
  linarith

end Erdos1189
