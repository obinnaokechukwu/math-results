module
public import Erdos1189.AreaStartupBudget
public import Erdos1189.AreaCountUpperRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- All sufficiently large sizes occur, and the genuine integer
construction realizes the prime area to O(k log k). -/
theorem area_count_lower_rate :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,0<enumeratedI k ∧
      primeArea (k:ℝ)-Real.log (enumeratedI k:ℝ)≤C*(k:ℝ)*Real.log (k:ℝ) := by
  obtain ⟨D,hD,hOmit⟩:=area_omitted_error
  refine ⟨D+4,by positivity,?_⟩
  have hLogNat:= (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hOmit,hLogNat,eventually_ge_atTop (64:ℕ)] with k hO hlog hk
  change 1≤Real.log (k:ℝ) at hlog
  let b:=areaStartupSize k
  obtain ⟨hb,hb2,hbk,_⟩:=areaStartupSize_bounds hk
  change 0<b at hb
  change k≤(b+1)^2 at hb2
  change 3*b+2≤k at hbk
  let K:=k-(3*b+2)
  have hKR:(K:ℝ)=(k:ℝ)-(3*b+2:ℕ):=by unfold K;rw [Nat.cast_sub hbk]
  obtain ⟨U,q,hU,hlo,hhi⟩:=area_greedy_prefix (K:ℝ) (by positivity)
  have hUC:areaPrefixCost U U.card=(∑ a∈U,areaSegmentCost a):=by
    unfold areaPrefixCost;rw [areaPrefixSlice_full]
  rw [←hUC] at hlo hhi
  let n:=∑ i:Fin U.card,(areaPrefixPrimes U i-1)
  have hn:areaPrefixCost U U.card=(n:ℝ):=areaPrefixCost_full U
  have hnK:n≤K:=by rw [hn] at hlo;exact_mod_cast hlo
  let r:=K-n
  have hBudget:2+3*b+(∑ i:Fin U.card,(areaPrefixPrimes U i-1))+r=k:=by
    change 2+3*b+n+r=k
    unfold r K
    omega
  have hLower:=area_startup_lower hb hb2 U q hU hBudget
  have hO':primeArea (k:ℝ)-primeArea (areaPrefixCost U U.card)≤D*k:=by
    apply hO U q hU
    · exact hlo.trans_eq hKR
    · rw [←hKR]
      exact hhi
  have hk0:0≤(k:ℝ):=by positivity
  have hLog2:Real.log 2≤1:=by
    have hh:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
    linarith
  have hLogMul:Real.log (2*(k:ℝ))≤2*Real.log (k:ℝ):=by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show k≠0 by omega))]
    linarith
  have hErr:(k:ℝ)*(1+Real.log (k:ℝ)+Real.log (2*(k:ℝ)))+D*k≤
      (D+4)*k*Real.log (k:ℝ):=by
    have he:1+Real.log (k:ℝ)+Real.log (2*(k:ℝ))≤4*Real.log (k:ℝ):=by linarith
    have hh:=mul_le_mul_of_nonneg_left he hk0
    have hh2:=mul_le_mul_of_nonneg_left hlog (mul_nonneg hD hk0)
    nlinarith
  exact ⟨hLower.1,by linarith [hLower.2,hO',hErr]⟩

/-- Full first assertion of the area theorem, in explicit convergent
Big-O form for the literal irreducible-set count. -/
theorem area_count_error :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ)|≤C*(k:ℝ)*Real.log (k:ℝ) := by
  obtain ⟨A,hA,hU⟩:=area_count_upper_rate
  obtain ⟨B,hB,hL⟩:=area_count_lower_rate
  refine ⟨max A B,(by linarith [le_max_left A B]),?_⟩
  filter_upwards [hL,eventually_ge_atTop (2:ℕ)] with k hl hk
  have hK:0≤(k:ℝ)*Real.log (k:ℝ):=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤k by omega)))
  have hUpper:=hU k hk
  have hLower:=hl.2
  have hA' : A*(k:ℝ)*Real.log (k:ℝ)≤max A B*(k:ℝ)*Real.log (k:ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left A B) hK
  have hB' : B*(k:ℝ)*Real.log (k:ℝ)≤max A B*(k:ℝ)*Real.log (k:ℝ) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right A B) hK
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos1189
