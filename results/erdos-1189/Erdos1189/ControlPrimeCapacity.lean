module
public import Erdos1189.ControlPrimeReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Finset Filter
open scoped Topology BigOperators

/-- Actual cardinal capacity of a fixed power reserve, using the proved
cost bound for its own prime labels. -/
theorem controlBand_card_eventually (a A:ℝ) (ha:0<a) (hA:0≤A) :
    ∀ᶠ x:ℝ in atTop,A*Real.log x≤((optionalBand (x^a)).card:ℝ) := by
  have hpow:=tendsto_rpow_atTop ha
  have hsmall:∀ᶠ x:ℝ in atTop,‖Real.log x‖≤(1/(8*a*(A+1)))*‖x^(a/2)‖:=
    (isLittleO_log_rpow_atTop (show 0<a/2 by positivity)).bound (by positivity)
  have hsmall':∀ᶠ x:ℝ in atTop,‖Real.log x‖≤(1/(A+1))*‖x^(a/2)‖:=
    (isLittleO_log_rpow_atTop (show 0<a/2 by positivity)).bound (by positivity)
  filter_upwards [hpow.eventually optionalBandCost_eventually,eventually_gt_atTop (1:ℝ),hsmall,hsmall'] with x hCost hx hsmall hsmall'
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hu:0<x^a:=Real.rpow_pos_of_pos hx0 _
  have hr:0<x^(a/2):=Real.rpow_pos_of_pos hx0 _
  have hc:(optionalBandCost (x^a):ℝ)≤((optionalBand (x^a)).card:ℝ)*(x^a):=by
    unfold optionalBandCost
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ p∈optionalBand (x^a),x^a:=sum_le_sum (fun p hp=>by
        have hh':=(primeListInterval_mem (by positivity :0≤x^a/2) hu.le).mp hp
        exact (by exact_mod_cast Nat.sub_le p 1 : ((p-1:ℕ):ℝ)≤p).trans hh'.2.2)
      _ = _:=by simp [nsmul_eq_mul]
  have hCard:x^a/(8*a*Real.log x)≤((optionalBand (x^a)).card:ℝ):=by
    have he:Real.log (x^a)=a*Real.log x:=by rw [Real.log_rpow hx0]
    rw [he] at hCost
    have he':(x^a)^2/(8*(a*Real.log x))=(x^a/(8*a*Real.log x))*x^a:=by ring
    rw [he'] at hCost
    exact le_of_mul_le_mul_right (hCost.trans hc) hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos hr] at hsmall hsmall'
  have hEq:(1/(8*a*(A+1)))*x^(a/2)=x^(a/2)/(8*a*(A+1)):=by ring
  have hEq':(1/(A+1))*x^(a/2)=x^(a/2)/(A+1):=by ring
  rw [hEq] at hsmall
  rw [hEq'] at hsmall'
  have h1:Real.log x*(8*a*(A+1))≤x^(a/2):=(le_div_iff₀ (by positivity)).mp hsmall
  have h2:Real.log x*(A+1)≤x^(a/2):=(le_div_iff₀ (by positivity)).mp hsmall'
  have hRoot:(x^(a/2))^2=x^a:=by rw [←Real.rpow_mul_natCast hx0.le];congr 1;ring
  have h3:x^(a/2)≤x^a/(8*a*Real.log x):=by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [←hRoot,pow_two]
    apply mul_le_mul_of_nonneg_left _ hr.le
    nlinarith [mul_nonneg (show 0≤8*a by positivity) (mul_nonneg hA hl.le)]
  exact (show A*Real.log x≤x^(a/2) by nlinarith).trans (h3.trans hCard)

/-- The actual required root/code and switch counts fit in the two
physical prime reserves for all sufficiently large x. -/
theorem controlPrime_capacity_eventually (δ b β a₀ a₁:ℝ) (h:ℕ)
    (hδ:0<δ) (hδb:δ≤b) (hβ:1<β) (ha₀:0<a₀) (ha₁:0<a₁) :
    ∀ᶠ x:ℝ in atTop,∀ P:PrimeBinParameters,
      P.lo=x^δ→P.hi=x^b→P.β=β→P.h=h→
      1+Fintype.card (RetainedPrimeBin P)*P.h≤(optionalBand (x^a₀)).card ∧
      (retainedLargeIndex P).card≤(optionalBand (x^a₁)).card := by
  let A:ℝ:=(b-δ)/Real.log β+4
  have hA:0≤A:=by
    unfold A
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hδb) (Real.log_pos hβ).le) (by positivity)
  have hb:0<b:=hδ.trans_le hδb
  filter_upwards [controlBand_card_eventually a₀ (1+A*(h:ℝ)) ha₀ (by positivity),
    controlBand_card_eventually a₁ A ha₁ hA,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h0 h1 hx hl
  intro P hlo hhi hRatio hDim
  have hx0:0<x:=by linarith
  have hRawEq:Real.log (P.hi/P.lo)/Real.log P.β+4=
      (b*Real.log x-δ*Real.log x)/Real.log β+4:=by
    rw [hlo,hhi,hRatio,Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (Real.rpow_pos_of_pos hx0 _).ne',
      Real.log_rpow hx0,Real.log_rpow hx0]
  have hRaw:=(rawPrimeBin_count_bound P).trans_eq hRawEq
  have hRaw':(Fintype.card (RawPrimeBin P):ℝ)≤A*Real.log x:=by
    have he:(b*Real.log x-δ*Real.log x)/Real.log β=(b-δ)/Real.log β*Real.log x:=by ring
    rw [he] at hRaw
    unfold A
    linarith
  have hRet:(Fintype.card (RetainedPrimeBin P):ℝ)≤A*Real.log x:=
    (show (Fintype.card (RetainedPrimeBin P):ℝ)≤(Fintype.card (RawPrimeBin P):ℝ) by exact_mod_cast retainedPrimeBin_card_le P).trans hRaw'
  have hBig:(retainedLargeIndex P).card≤Fintype.card (RetainedPrimeBin P):=
    (by simpa using Fintype.card_le_of_injective (retainedLargeEmbedding P) (retainedLargeEmbedding P).injective)
  constructor
  · have hM:=mul_le_mul_of_nonneg_right hRet (Nat.cast_nonneg h)
    rw [hDim]
    exact_mod_cast (show 1+(Fintype.card (RetainedPrimeBin P):ℝ)*(h:ℝ)≤((optionalBand (x^a₀)).card:ℝ) by nlinarith)
  · exact_mod_cast (show ((retainedLargeIndex P).card:ℝ)≤((optionalBand (x^a₁)).card:ℝ) from
      (show ((retainedLargeIndex P).card:ℝ)≤(Fintype.card (RetainedPrimeBin P):ℝ) by exact_mod_cast hBig).trans (hRet.trans h1))

end Erdos1189
