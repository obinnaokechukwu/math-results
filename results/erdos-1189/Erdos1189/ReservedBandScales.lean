module
public import Erdos1189.OddPrimeExtras
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter

/-- Actual power bands at successive exponents satisfying b<2a
have enough total cost to cover the next endpoint. -/
theorem next_band_endpoint_eventually (a b:ℝ) (ha:0<a) (hab:b<2*a) :
    ∀ᶠ x:ℝ in atTop,x^b≤(optionalBandCost (x^a):ℝ) := by
  let e:ℝ := (2*a-b)/2
  have he:0<e:=by dsimp [e];linarith
  have ht:=tendsto_rpow_atTop ha
  have hp:=ht.eventually optionalBandCost_eventually
  have hR:∀ᶠ x:ℝ in atTop,8*a/e≤x^e:=(tendsto_rpow_atTop he).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hp,hR] with x hx hp hR
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hlogx:=Real.log_le_rpow_div hx0.le he
  have hlogbound:8*a*Real.log x≤x^(2*a-b):=by
    have h1:=mul_le_mul_of_nonneg_left hlogx (by positivity:0≤8*a)
    have h2:=mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hx0.le e)
    have h3:8*a*(x^e/e)=(8*a/e)*x^e:=by ring
    rw [h3] at h1
    have h4:x^e*x^e=x^(2*a-b):=by
      rw [←Real.rpow_add hx0]
      congr 1
      dsimp [e];ring
    exact h1.trans (h2.trans_eq h4)
  have hden:0<8*Real.log (x^a):=by rw [Real.log_rpow hx0];positivity
  have hmain:x^b≤(x^a)^2/(8*Real.log (x^a)):=by
    apply (le_div_iff₀ hden).mpr
    rw [Real.log_rpow hx0,←Real.rpow_mul_natCast hx0.le]
    have hmul:=mul_le_mul_of_nonneg_left hlogbound (Real.rpow_nonneg hx0.le b)
    have hr:x^b*x^(2*a-b)=x^(a*(2:ℕ)):=
      by rw [←Real.rpow_add hx0];congr 1;push_cast;ring
    rw [hr] at hmul
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hmul
  exact hmain.trans hp

noncomputable def finalBandEndpoint (x:ℝ) : ℝ := Real.sqrt (x/Real.log x)

theorem finalBandEndpoint_atTop : Tendsto finalBandEndpoint atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  have hR:∀ᶠ x:ℝ in atTop,2*(max R 0)^2≤x^(1/2:ℝ):=
    (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hR] with x hx hR
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hlog:=Real.log_le_rpow_div hx0.le (by norm_num : 0<(1/2:ℝ))
  have hs:0<x^(1/2:ℝ):=Real.rpow_pos_of_pos hx0 _
  have hs2:(x^(1/2:ℝ))^2=x:=by rw [←Real.rpow_mul_natCast hx0.le];norm_num
  have hlow : x^(1/2:ℝ)/2≤x/Real.log x:=by
    apply (le_div_iff₀ hl).mpr
    have hh:=mul_le_mul_of_nonneg_right hlog hs.le
    nlinarith only [hh,hs2]
  have hsq:(max R 0)^2≤x/Real.log x:=(by linarith : (max R 0)^2≤x^(1/2:ℝ)/2).trans hlow
  have hh:=Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (le_max_right _ _)] at hh
  exact (le_max_left _ _).trans hh

/-- The last reserved interval has endpoint at most sqrt x, and
its true selectable cost is at least x/(8 log² x). -/
theorem final_band_endpoint_eventually : ∀ᶠ x:ℝ in atTop,
    finalBandEndpoint x≤x^(1/2:ℝ) ∧
      x/(8*(Real.log x)^2)≤(optionalBandCost (finalBandEndpoint x):ℝ) := by
  have hp:=finalBandEndpoint_atTop.eventually optionalBandCost_eventually
  have hbig:=finalBandEndpoint_atTop.eventually_ge_atTop (2:ℝ)
  have hlog:=Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ)
  filter_upwards [eventually_gt_atTop (1:ℝ),hp,hbig,hlog] with x hx hp hbig hlog
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hu0:0<finalBandEndpoint x:=by linarith
  have hlu:0<Real.log (finalBandEndpoint x):=Real.log_pos (by linarith)
  have hquot:x/Real.log x≤x:=by
    exact (div_le_iff₀ hl).mpr (by nlinarith)
  have hs:finalBandEndpoint x≤x^(1/2:ℝ):=by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hquot
  have hls:Real.log (finalBandEndpoint x)≤Real.log x:=by
    calc
      _ ≤ Real.log (x^(1/2:ℝ)):=Real.log_le_log hu0 hs
      _ ≤ _ := by rw [Real.log_rpow hx0];linarith
  have hsq:(finalBandEndpoint x)^2=x/Real.log x:=Real.sq_sqrt (div_nonneg hx0.le hl.le)
  have hCost:x/(8*(Real.log x)^2)≤(finalBandEndpoint x)^2/(8*Real.log (finalBandEndpoint x)):=by
    rw [hsq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    field_simp [hl.ne']
    exact hls
  exact ⟨hs,hCost.trans hp⟩

/-- At the first reserved endpoint y itself, all band primes are odd
and occur in the preexisting base-extra list. -/
theorem initial_odd_band_eventually (δ:ℝ) (hδ:0<δ) :
    ∀ᶠ x:ℝ in atTop,optionalBandCost (x^δ)≤oddExtraCost ⌊x^δ⌋₊ := by
  have hu:= (tendsto_rpow_atTop hδ).eventually_ge_atTop (4:ℝ)
  filter_upwards [hu] with x hu
  apply Finset.sum_le_sum_of_subset
  intro p hp
  have hu0:0≤x^δ:=by linarith
  have h:= (primeListInterval_mem (by linarith : 0≤x^δ/2) hu0).mp hp
  have hp2:p≠2:=fun he=>by subst p;norm_num at h;linarith [h.2.1]
  exact Finset.mem_erase.mpr ⟨hp2,Nat.mem_primesLE.mpr ⟨Nat.le_floor h.2.2,h.1⟩⟩

end Erdos1189
