module
public import Erdos1189.OfficialAnswers
public import Erdos1189.AreaModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open Filter Asymptotics
open scoped Topology

/-- Elementary transfer of the manuscript's stronger O-error and real area
asymptotic to the actual sequence counting irreducible modulus sets.
This is a reusable implication, not the final unconditional prize theorem. -/
theorem official_count_equivalent_of_area
    (hError : ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ)|≤C*(k:ℝ)*Real.log (k:ℝ))
    (hArea : primeArea ~[atTop]
      (fun s:ℝ=>(4*Real.sqrt areaTau/3)*s^(3/2:ℝ)/Real.sqrt (Real.log s))) :
    (fun k:ℕ=>Real.log (irreducibleCount k:ℝ)) ~[atTop] erdos_1189.parts.i.answer := by
  obtain ⟨C,hC,hError⟩:=hError
  let D : ℝ := 4*Real.sqrt areaTau/3
  have hD : 0<D := by
    have hTau := areaTau_pos
    unfold D
    positivity
  let scale (k : ℕ) : ℝ := D*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ))
  have hNat : Tendsto (fun k:ℕ=>(k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : ∀ᶠ k:ℕ in atTop,1≤Real.log (k:ℝ) :=
    (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop _
  have hxEvent : ∀ᶠ k:ℕ in atTop,1<(k:ℝ) := hNat.eventually_gt_atTop _
  have hScalePos : ∀ᶠ k:ℕ in atTop,0<scale k := by
    filter_upwards [hxEvent,hLog] with k hx hL
    unfold scale
    exact div_pos (mul_pos hD (Real.rpow_pos_of_pos (by linarith) _))
      (Real.sqrt_pos.mpr (by linarith))
  have hQuarter := ((isLittleO_log_rpow_atTop (r:=(1/4:ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp hNat).pow 2
  have hBound : Tendsto (fun k:ℕ=>(C/D)*(Real.log (k:ℝ)/(k:ℝ)^(1/4:ℝ))^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun k:ℕ=>(Real.log (k:ℝ)/(k:ℝ)^(1/4:ℝ))^2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,zero_pow (by decide : (2:ℕ)≠0)] using hQuarter
    simpa only [mul_zero] using hh.const_mul (C/D)
  have hAbs : Tendsto (fun k:ℕ=>|(Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ))/scale k|) atTop (𝓝 0) := by
    apply squeeze_zero' (by filter_upwards with k; exact abs_nonneg _) ?_ hBound
    filter_upwards [hError,hxEvent,hLog,hScalePos] with k hE hx hL hS
    let x : ℝ := k
    let L : ℝ := Real.log x
    have hx0 : 0<x := by dsimp [x]; linarith
    have hL1 : 1≤L := hL
    have hL0 : 0<L := by linarith
    have hSqrt : 0<Real.sqrt L := Real.sqrt_pos.mpr hL0
    have hHalf : 0<x^(1/2:ℝ) := Real.rpow_pos_of_pos hx0 _
    have hQ : 0<x^(1/4:ℝ) := Real.rpow_pos_of_pos hx0 _
    have hsq : (x^(1/4:ℝ))^2=x^(1/2:ℝ) := by
      rw [←Real.rpow_mul_natCast hx0.le]
      norm_num
    have hroot : Real.sqrt L≤L := by
      rw [Real.sqrt_le_left (by linarith : 0≤L)]
      nlinarith
    have hScale : scale k=D*(x*x^(1/2:ℝ))/Real.sqrt L := by
      unfold scale
      change D*x^(3/2:ℝ)/Real.sqrt L=_
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx0,Real.rpow_one]
    calc
      _ = |Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ)|/scale k := by
        rw [abs_div,abs_of_pos hS]
      _ ≤ C*x*L/scale k := div_le_div_of_nonneg_right hE hS.le
      _ = (C/D)*(L*Real.sqrt L)/x^(1/2:ℝ) := by
        rw [hScale]
        field_simp [hD.ne',hx0.ne',hHalf.ne',hSqrt.ne']
      _ ≤ (C/D)*L^2/x^(1/2:ℝ) := by
        apply div_le_div_of_nonneg_right _ hHalf.le
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hD.le)
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hroot hL0.le
      _ = (C/D)*(L/x^(1/4:ℝ))^2 := by
        rw [div_pow,hsq,mul_div_assoc]
  have hDiff : Tendsto (fun k:ℕ=>
      (Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ))/scale k) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero,Real.norm_eq_abs] using hAbs
  have hAreaNat : (fun k:ℕ=>primeArea (k:ℝ)) ~[atTop] scale := hArea.comp_tendsto hNat
  have hA := (isEquivalent_iff_tendsto_one (hScalePos.mono fun _ h=>h.ne')).mp hAreaNat
  have hSum := hDiff.add hA
  simp only [zero_add] at hSum
  have hGoal : Tendsto (fun k:ℕ=>Real.log (enumeratedI k:ℝ)/scale k) atTop (𝓝 1) := by
    apply hSum.congr'
    filter_upwards with k
    change (Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ))/scale k +
      primeArea (k:ℝ)/scale k = Real.log (enumeratedI k:ℝ)/scale k
    rw [sub_div,sub_add_cancel]
  have hEq := (isEquivalent_iff_tendsto_one (hScalePos.mono fun _ h=>h.ne')).mpr hGoal
  have hAns : erdos_1189.parts.i.answer = scale := by
    funext k
    change (4*Real.sqrt bbmstTau/3)*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ)) =
      (4*Real.sqrt areaTau/3)*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ))
    rw [official_tau_eq]
  rw [hAns]
  simpa only [official_count_eq] using hEq

/-- The manuscript's sharp reciprocal constant implies the weaker official
Theta statement. A separately proved sharp endpoint is required to use it. -/
theorem official_reciprocal_theta_of_sharp
    (h : (fun k:ℕ=>(enumeratedR k:ℝ)) ~[atTop]
      (fun k:ℕ=>(3/2-Real.log 2)*Real.log (k:ℝ))) :
    maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer := by
  have hc : (3/2-Real.log 2:ℝ)≠0 := by
    have hl := Real.log_lt_sub_one_of_pos (show 0<(2:ℝ) by norm_num) (by norm_num)
    linarith
  have hEq : maxReciprocalSum = fun k:ℕ=>(enumeratedR k:ℝ) := funext official_reciprocal_eq
  rw [hEq]
  change (fun k:ℕ=>(enumeratedR k:ℝ)) =Θ[atTop] (fun k:ℕ=>Real.log (k:ℝ))
  exact h.isTheta.of_const_mul_right hc

end Erdos1189
