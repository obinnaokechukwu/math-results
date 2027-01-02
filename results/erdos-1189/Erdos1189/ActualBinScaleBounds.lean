module
public import Erdos1189.PrimeBinSupplyBounds
public import Erdos1189.ConstructionParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- The actual retained roster has logarithmic bin count, with
one fixed constant independent of the cutoff and actual reserve. -/
theorem actual_bin_log_bound {ε C:ℝ} (K:ConstructionParameters ε C) :
    ∃ B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in atTop,∀ P:PrimeBinParameters,
      P.lo=z^K.delta→P.hi=z^(1/2-K.eta)→P.β=1+K.theta→
      (Fintype.card (RetainedPrimeBin P):ℝ)≤B*Real.log z := by
  let B:=1/Real.log (1+K.theta)+4
  have hβ:1<1+K.theta:=by linarith [K.theta_pos]
  have hlogβ:0<Real.log (1+K.theta):=Real.log_pos hβ
  refine ⟨B,by dsimp [B];positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with z hz hl P hlo hhi hRatio
  have hz0:0<z:=by linarith
  have hEq:Real.log (P.hi/P.lo)/Real.log P.β+4=
      ((1/2-K.eta)*Real.log z-K.delta*Real.log z)/Real.log (1+K.theta)+4:=by
    rw [hlo,hhi,hRatio,Real.log_div (Real.rpow_pos_of_pos hz0 _).ne'
      (Real.rpow_pos_of_pos hz0 _).ne',Real.log_rpow hz0,Real.log_rpow hz0]
  have h: (Fintype.card (RawPrimeBin P):ℝ)≤
      ((1/2-K.eta)*Real.log z-K.delta*Real.log z)/Real.log (1+K.theta)+4:=
    (rawPrimeBin_count_bound P).trans_eq hEq
  have hNum:(1/2-K.eta)*Real.log z-K.delta*Real.log z≤Real.log z:=by
    have hx:=mul_nonneg (show 0≤1-(1/2-K.eta)+K.delta by linarith [K.eta_pos,K.delta_pos])
      (show 0≤Real.log z by linarith)
    linarith only [hx]
  have hBound:=h.trans (add_le_add (div_le_div_of_nonneg_right hNum hlogβ.le) (le_refl 4))
  have hRet:(Fintype.card (RetainedPrimeBin P):ℝ)≤Fintype.card (RawPrimeBin P):=by exact_mod_cast retainedPrimeBin_card_le P
  have hB:Real.log z/Real.log (1+K.theta)+4≤B*Real.log z:=by
    dsimp [B]
    rw [add_mul]
    have he:1/Real.log (1+K.theta)*Real.log z=Real.log z/Real.log (1+K.theta):=by ring
    rw [he]
    linarith
  exact hRet.trans (hBound.trans hB)

/-- Actual endpoints are positive and bounded by the small
power cutoff, making every pair of distinct bins feasible.
This also gives each singleton a valid type. -/
theorem actual_bin_endpoint_bounds (z η:ℝ) (x:ℕ) (P:PrimeBinParameters)
    (hz:1<z) (hη:0<η) (hhi:P.hi=z^(1/2-η)) (hx:x=⌊z⌋₊) :
    (∀ a:RetainedPrimeBin P,0<rawPrimeBinEnd P a.val) ∧
    (∀ a a':RetainedPrimeBin P,rawPrimeBinEnd P a.val*rawPrimeBinEnd P a'.val≤x) ∧
    (∀ a:RetainedPrimeBin P,rawPrimeBinEnd P a.val≤x) := by
  have hz0:0<z:=by linarith
  have hPos (a:RetainedPrimeBin P):0<rawPrimeBinEnd P a.val:=by
    let q:RetainedPrimeCode P a:=fun _=>⟨0,retainedPrimeLevel_pos P a⟩
    have hp:retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
      roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
    exact (rawPrimeBin_prime_range P a.val hp).1.pos.trans_le (rawPrimeBin_end P a.val hp).1
  have hUp (a:RetainedPrimeBin P):(rawPrimeBinEnd P a.val:ℝ)≤z^(1/2-η):=
    hhi ▸ rawPrimeBin_end_le P a.val
  refine ⟨hPos,?_ ,?_⟩
  · intro a a'
    rw [hx]
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _ ≤ z^(1/2-η)*z^(1/2-η):=mul_le_mul (hUp a) (hUp a') (Nat.cast_nonneg _) (by positivity)
      _ = z^((1/2-η)+(1/2-η)):=(Real.rpow_add hz0 _ _).symm
      _ ≤ z^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
      _ = z:=Real.rpow_one _
  · intro a
    rw [hx]
    apply Nat.le_floor
    calc
      _ ≤ z^(1/2-η):=hUp a
      _ ≤ z^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
      _ = z:=Real.rpow_one _

end Erdos1189
