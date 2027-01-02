module
public import Erdos1189.PrimeBinSupplyBounds
public import Erdos1189.PrimeInterval
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology BigOperators

/-- The paper's actual real endpoints, ceil discard threshold, and
fixed codeword length. Reserved primes are literal finite labels. -/
noncomputable def actualPrimeBinParameters (x δ α b θ:ℝ) (h:ℕ) (R:Finset ℕ)
    (hx:1≤x) (hδ:0<δ) (hδα:δ≤α) (hαb:α≤b) (hθ:0<θ) (hh:0<h) : PrimeBinParameters where
  lo:=x^δ
  mid:=x^α
  hi:=x^b
  β:=1+θ
  reserve:=R
  threshold:=⌈x^(δ/2)⌉₊
  h:=h
  lo_pos:=Real.rpow_pos_of_pos (by linarith) _
  lo_mid:=Real.rpow_le_rpow_of_exponent_le hx hδα
  mid_hi:=Real.rpow_le_rpow_of_exponent_le hx hαb
  ratio_gt:=by linarith
  threshold_pos:=by
    have h1:1≤x^(δ/2):=Real.one_le_rpow hx (by positivity)
    have hh':(1:ℝ)≤(⌈x^(δ/2)⌉₊:ℝ):=h1.trans (Nat.le_ceil _)
    exact Nat.pos_of_ne_zero (fun h=>by rw [h,Nat.cast_zero] at hh';linarith)
  h_pos:=hh

/-- The discarded bins and exact power rounding have vanishing
reciprocal loss, uniformly in the actual reserved-prime roster.
The estimate uses the genuine finite bin loss and Mertens interval. -/
theorem actualPrimeBin_loss_eventually (δ α b θ:ℝ) (h:ℕ)
    (hδ:0<δ) (hδα:δ≤α) (hαb:α≤b) (hθ:0<θ) (hh:0<h) :
    ∀ ε:ℝ,0<ε→∀ᶠ x:ℝ in atTop,∀ (P:PrimeBinParameters),
      P.lo=x^δ→P.mid=x^α→P.hi=x^b→P.β=1+θ→P.threshold=⌈x^(δ/2)⌉₊→P.h=h→
      primeBinReciprocal (droppedBinPrimes P)<ε := by
  obtain ⟨C,hC,hM⟩:=primePowerInterval_reciprocal_error
  let β:=1+θ
  have hβ:1<β:=by unfold β;linarith
  have hb:0<b:=hδ.trans_le (hδα.trans hαb)
  have hβlog:0<Real.log β:=Real.log_pos hβ
  let A:ℝ:=(b-δ)/Real.log β+4
  have hA:0≤A:=by
    unfold A
    exact add_nonneg (div_nonneg (sub_nonneg.mpr (hδα.trans hαb)) hβlog.le) (by positivity)
  let K:ℝ:=Real.log (b/δ)+C/δ+C/b
  have hK:0≤K:=by
    have h1:1≤b/δ:=(le_div_iff₀ hδ).mpr (by simpa using hδα.trans hαb)
    unfold K
    exact add_nonneg (add_nonneg (Real.log_nonneg h1) (div_nonneg hC hδ.le)) (div_nonneg hC hb.le)
  let e:ℝ:=δ/(2*(h:ℝ))
  have he:0<e:=by unfold e;positivity
  have hLog:Tendsto (fun x:ℝ=>Real.log x / x^(δ/2)) atTop (𝓝 0):=
    (isLittleO_log_rpow_atTop (show 0<δ/2 by positivity)).tendsto_div_nhds_zero
  have hRoot:Tendsto (fun x:ℝ=>(β*(h:ℝ)*K)/x^e) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop he)
  have hFinal: Tendsto (fun x:ℝ=>2*A*(Real.log x / x^(δ/2))+(β*(h:ℝ)*K)/x^e) atTop (𝓝 0):=by
    simpa using (hLog.const_mul (2*A)).add hRoot
  intro ε hε
  filter_upwards [(tendsto_order.mp hFinal).2 ε hε,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,(tendsto_rpow_atTop hδ).eventually_ge_atTop 2] with x hF hx hlog hxa
  intro P hlo _hmid hhi hRatio hThreshold hDim
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hCountR:Real.log (P.hi/P.lo)/Real.log P.β+4=
      (b*Real.log x-δ*Real.log x)/Real.log β+4:=by
    rw [hlo,hhi,hRatio,Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (Real.rpow_pos_of_pos hx0 _).ne',
      Real.log_rpow hx0,Real.log_rpow hx0]
  have hCount:=(rawPrimeBin_count_bound P).trans_eq hCountR
  have hCount':(Fintype.card (RawPrimeBin P):ℝ)≤A*Real.log x:=by
    change _≤((b-δ)/Real.log β+4)*Real.log x
    have hEq:(b*Real.log x-δ*Real.log x)/Real.log β=(b-δ)/Real.log β*Real.log x:=by ring
    rw [hEq] at hCount
    linarith
  have hPower:0<x^(δ/2):=Real.rpow_pos_of_pos hx0 _
  have hPower1:1≤x^(δ/2):=Real.one_le_rpow hx.le (by positivity)
  have hTh:(P.threshold:ℝ)≤2*x^(δ/2):=by
    rw [hThreshold]
    linarith [Nat.ceil_lt_add_one hPower.le]
  have hThRate:(P.threshold:ℝ)/P.lo≤2/x^(δ/2):=by
    rw [hlo]
    have hSq:(x^(δ/2))^2=x^δ:=by rw [←Real.rpow_mul_natCast hx0.le];congr 1;ring
    rw [←hSq]
    apply (div_le_div_iff₀ (pow_pos hPower _) hPower).mpr
    have hh':=(mul_le_mul_of_nonneg_right hTh hPower.le)
    nlinarith
  have hRootLo:x^e≤binRoot P.h P.threshold:=by
    rw [hDim,hThreshold]
    unfold binRoot e
    have hE:δ/(2*(h:ℝ))=(δ/2)*(1/(h:ℝ)):=by ring
    rw [hE,Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow hPower.le (Nat.le_ceil _) (by positivity)
  have hMassR:primeReciprocalHarmonic P.hi-primeReciprocalHarmonic P.lo=
      primeBinReciprocal (primeListInterval (x^δ) (x^b)):=by
    rw [hlo,hhi,←primeListInterval_reciprocal (Real.rpow_le_rpow_of_exponent_le hx.le (hδα.trans hαb))]
    simp only [primeBinReciprocal,one_div]
  have hMass:=(rawPrimeBin_mass_le P).trans_eq hMassR
  have hM':primeBinReciprocal (primeListInterval (x^δ) (x^b))≤K:=by
    have hh':=hM δ b x hδ (hδα.trans hαb) hx hxa
    have hErr:= (abs_le.mp hh').2
    have h1:C/(δ*Real.log x)≤C/δ:=div_le_div_of_nonneg_left hC hδ (by nlinarith)
    have h2:C/(b*Real.log x)≤C/b:=div_le_div_of_nonneg_left hC hb (by nlinarith)
    unfold K primeBinReciprocal
    simp only [one_div]
    linarith
  have hMass':(∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a))≤K:=
    hMass.trans hM'
  have hLoss:=actualBinPrime_loss P
  have h1:(Fintype.card (RawPrimeBin P):ℝ)*((P.threshold:ℝ)/P.lo)≤2*A*(Real.log x/x^(δ/2)):=by
    have h0:0≤(P.threshold:ℝ)/P.lo:=div_nonneg (Nat.cast_nonneg _) P.lo_pos.le
    have h:=mul_le_mul hCount' hThRate h0 (mul_nonneg hA hl.le)
    convert h using 1; ring
  have h2:P.β*((P.h:ℝ)/binRoot P.h P.threshold)*
        (∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a))≤β*(h:ℝ)*K/x^e:=by
    have hCoeff:P.β*((P.h:ℝ)/binRoot P.h P.threshold)=β*((h:ℝ)/binRoot h P.threshold):=by rw [hRatio,hDim]
    rw [hCoeff]
    have heP:0<x^e:=Real.rpow_pos_of_pos hx0 _
    have hRootLo':x^e≤binRoot h P.threshold:=by rw [←hDim];exact hRootLo
    have hm:=div_le_div_of_nonneg_left (Nat.cast_nonneg h) heP hRootLo'
    have hm':=mul_le_mul_of_nonneg_left hm (show 0≤β by linarith)
    have hMass0:0≤∑ a:RawPrimeBin P,primeBinReciprocal (rawPrimeBin P a):=
      sum_nonneg (fun a _=>primeBinReciprocal_nonneg _)
    have hh':=mul_le_mul hm' hMass' hMass0 (by positivity :0≤β*((h:ℝ)/x^e))
    convert hh' using 1; ring
  linarith

end Erdos1189
