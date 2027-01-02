module
public import Erdos1189.RelaxedCandidateScale
public import Erdos1189.RelaxedMassExpansion
public import Erdos1189.RelaxedSmoothUpper
public import Erdos1189.RelaxedSmoothLower
public import Erdos1189.ReciprocalExtrema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem relaxed_loss_lower_eventually : ∀ᶠ k:ℕ in atTop,
    let X:=⌊reciprocalScale (k:ℝ)/2⌋₊
    cutoffHarmonic k*((Nat.primesLE X).card:ℝ)/(X:ℝ)≤8 := by
  have ht:Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hy:Tendsto (fun k:ℕ=>reciprocalScale (k:ℝ)/2) atTop atTop:=(reciprocalScale_atTop.comp ht).atTop_div_const (by norm_num)
  have hx:Tendsto (fun k:ℕ=>(⌊reciprocalScale (k:ℝ)/2⌋₊:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hy)
  have hPi:= (primeCountStep_ratio.comp hx).eventually (gt_mem_nhds (by norm_num:(1:ℝ)<2))
  filter_upwards [hPi,reciprocalScale_cutoffs_eventually] with k hPi hs
  let X:=⌊reciprocalScale (k:ℝ)/2⌋₊
  obtain ⟨hk,hL,_,hX,_,_,_⟩:=hs
  have hkR: (4:ℝ)≤k:=by exact_mod_cast hk
  have hx0:0<(X:ℝ):=(Real.sqrt_pos.mpr (by linarith)).trans_le hX
  have hlogX : Real.log (k:ℝ)/2≤Real.log (X:ℝ):=by
    have h:=Real.log_le_log (Real.sqrt_pos.mpr (by linarith : 0<(k:ℝ))) hX
    rwa [Real.log_sqrt (by linarith : 0≤(k:ℝ))] at h
  have hlx:0<Real.log (X:ℝ):=by linarith
  change primeCountStep (X:ℝ)/((X:ℝ)/Real.log (X:ℝ))<2 at hPi
  rw [primeCountStep,Nat.floor_natCast,←Nat.primesLE_card_eq_primeCounting] at hPi
  have hp:= (div_lt_iff₀ (div_pos hx0 hlx)).mp hPi
  have hp' : ((Nat.primesLE X).card:ℝ)*Real.log (X:ℝ)≤2*X:=by
    apply le_of_lt
    apply (lt_div_iff₀ hlx).mp
    simpa [mul_div_assoc] using hp
  have hh := (cutoffHarmonic_real_bounds (by linarith : 1≤(k:ℝ))).2
  rw [Nat.floor_natCast] at hh
  have hH : cutoffHarmonic k≤4*Real.log (X:ℝ):=by linarith
  apply (div_le_iff₀ hx0).mpr
  calc
    _≤(4*Real.log (X:ℝ))*((Nat.primesLE X).card:ℝ):=mul_le_mul_of_nonneg_right hH (by positivity)
    _≤8*(X:ℝ):=by nlinarith

theorem relaxed_loss_upper_eventually : ∀ᶠ k:ℕ in atTop,
    1+cutoffHarmonic k*((k:ℝ)/(reciprocalScale (k:ℝ)*(reciprocalScale (k:ℝ)-1)))≤5 := by
  filter_upwards [reciprocalScale_cutoffs_eventually] with k hs
  obtain ⟨hk,hL,hY,_,_,_,_⟩:=hs
  let Y:=reciprocalScale (k:ℝ)
  have hkR: (4:ℝ)≤k:=by exact_mod_cast hk
  have hy:4≤Y:=hY
  have hsq : Y^2=(k:ℝ)*Real.log (k:ℝ):=Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hh := (cutoffHarmonic_real_bounds (by linarith : 1≤(k:ℝ))).2
  rw [Nat.floor_natCast] at hh
  change 1+cutoffHarmonic k*((k:ℝ)/(Y*(Y-1)))≤5
  have hpos:0<Y*(Y-1):=mul_pos (by linarith) (by linarith)
  have hR : cutoffHarmonic k*(k:ℝ)≤4*(Y*(Y-1)):=by
    have h:=mul_le_mul_of_nonneg_right hh (show 0≤(k:ℝ) by positivity)
    nlinarith [mul_nonneg (show 0≤Y by linarith) (show 0≤Y-2 by linarith)]
  rw [←mul_div_assoc]
  linarith [(div_le_iff₀ hpos).mpr hR]

/-- The exact finite divisor relaxation has the sharp two-term bounded-error
asymptotic of Proposition 10.1. -/
theorem relaxed_divisor_asymptotic :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |(relaxedDivisorValue k:ℝ)-((3/2-Real.log 2)*Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/2)|≤C := by
  obtain ⟨A,hA,ha⟩:=smooth_scaled_expression_error (1/4) 1 (by norm_num) (by norm_num)
  obtain ⟨B,hB,hb⟩:=smoothCutoff_mass_error
  refine ⟨A+B+8,by linarith,?_⟩
  filter_upwards [ha,reciprocalScale_cutoffs_eventually,relaxed_lower_candidate_eventually,
    relaxed_loss_lower_eventually,relaxed_loss_upper_eventually,eventually_ge_atTop (5:ℕ)] with k ha hs hCand hLow hUp hk
  let Y:=reciprocalScale (k:ℝ)
  let X:=⌊Y/2⌋₊
  obtain ⟨hk4,hL,hY,hXsqrt,hXlo,hXhi,hYk⟩:=hs
  have hXk:(X:ℝ)≤(k:ℝ):=by linarith
  have hX0:0<X:=by
    have h:0<(X:ℝ):=by linarith
    exact_mod_cast h
  have hYsqrt:Real.sqrt (k:ℝ)≤Y:=by linarith
  have hxF:=ha (X:ℝ) (by change 1/4*Y≤(X:ℝ); change Y/4≤(X:ℝ) at hXlo; linarith) (by linarith)
  have hyF:=ha Y (by linarith) (by change Y≤1*Y; rw [one_mul])
  have hxM:=hb k (X:ℝ) hk4 hXsqrt hXk
  have hyM:=hb k Y hk4 hYsqrt hYk
  obtain ⟨N,hN,hd⟩:=hCand
  have hLower:=relaxed_smooth_lower k X N hX0 hN hd
  obtain ⟨M,hM,hEq⟩:=relaxed_attains (relaxedPeriods_nonempty hk)
  have hUpper:=relaxed_candidate_smooth_upper k M Y (by omega) hYsqrt (by linarith) hM
  rw [reciprocalMass_eq_weight,←hEq] at hUpper
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hxF).1,(abs_le.mp hxF).2,(abs_le.mp hyF).1,(abs_le.mp hyF).2,
    (abs_le.mp hxM).1,(abs_le.mp hxM).2,(abs_le.mp hyM).1,(abs_le.mp hyM).2]

end Erdos1189
