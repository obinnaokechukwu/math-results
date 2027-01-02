module
public import Erdos1189.ConstructionStepBound
public import Erdos1189.ControlTypeGeometry
public import Erdos1189.PrimeBinSupplyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- Actual original tuple count for every retained type is smaller
than the entire gap-free optional interval, uniformly in the
retained bin selection. This is the original signed-step bound
with three saving factors, or the power saving for short types. -/
theorem actual_tuple_increment_bound_eventually (δ η:ℝ)
    (hδ:0<δ) (hη:0<η) (hη':η<1/20) :
    ∀ᶠ z:ℝ in atTop,∀ P:PrimeBinParameters,
      P.lo=z^δ→P.hi=z^(1/2-η)→
      ∀ (x b:ℕ), (x:ℝ)≤z→∀ (large:Fin b↪RetainedPrimeBin P)
        (A:ConstructionType large (fun a=>rawPrimeBinEnd P a.val) x),
        (Fintype.card (ConstructionTuple (RetainedPrimeCode P) A):ℝ)≤z/(8*(Real.log z)^2) := by
  obtain ⟨C,hC,hPop⟩:=retainedPrimeBin_population_bound
  let B:=max ((C/δ)^3) 1
  have hB:0≤B:=le_trans zero_le_one (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 5,
    Real.tendsto_log_atTop.eventually_ge_atTop (C/δ),
    small_type_log_savings_eventually η hη,
    log_step_fits_optional_interval B hB] with z hz hLo hLog hShort hFit P hlo hhi x b hx large A
  have hz0:0<z:=by linarith
  have hL:0<Real.log z:=Real.log_pos hz
  have hCδ:0≤C/δ:=div_nonneg hC hδ.le
  have hPop':∀ a:RetainedPrimeBin P,
      (Fintype.card (RetainedPrimeCode P a):ℝ)≤(C/δ)/Real.log z*(rawPrimeBinEnd P a.val:ℝ):=
    hPop P z δ hz hδ (hlo.symm ▸ hLo) hlo.ge
  have hBin (a:RetainedPrimeBin P) (q:RetainedPrimeCode P a):0<retainedPrimeLabel P a q ∧ retainedPrimeLabel P a q≤rawPrimeBinEnd P a.val:=by
    have hp:retainedPrimeLabel P a q∈rawPrimeBin P a.val:=
      roundedBin_subset _ _ _ (retainedPrimeLabel_mem P a q)
    exact ⟨(rawPrimeBin_prime_range P a.val hp).1.pos,(rawPrimeBin_end P a.val hp).1⟩
  have hCard:=control_bin_card_bound (fun a:RetainedPrimeBin P=>rawPrimeBinEnd P a.val)
    (retainedPrimeLabel P) (retainedPrimeLabel_inj P) hBin
  have hStep:(Fintype.card (ConstructionTuple (RetainedPrimeCode P) A):ℝ)≤B*z/(Real.log z)^3:=by
    by_cases hA:3≤A.val.card
    · have ht:=constructionTuple_three_log_bound (Q:=RetainedPrimeCode P) A
        (Real.log z) (C/δ) hL hCδ hLog hA (fun a _=>hPop' a)
      refine ht.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul (le_max_left _ _) hx (Nat.cast_nonneg _) hB
    · have hA2:A.val.card≤2:=by omega
      have hprod:(∏ a∈A.val,(rawPrimeBinEnd P a.val:ℝ))≤z^(1-2*η):=calc
        _ ≤ ∏ _a∈A.val,z^(1/2-η):=
          Finset.prod_le_prod₀ (fun _ _=>Nat.cast_nonneg _) (fun a _=>hhi ▸ rawPrimeBin_end_le P a.val)
        _ = (z^(1/2-η))^A.val.card:=Finset.prod_const _
        _ ≤ (z^(1/2-η))^2:=
          pow_le_pow_right₀ (Real.one_le_rpow hz.le (by linarith)) hA2
        _ = z^(1-2*η):=by rw [←Real.rpow_mul_natCast hz0.le];congr 1; push_cast; ring
      have ht:=constructionTuple_small_bound (Q:=RetainedPrimeCode P) A _ (fun a _=>hCard a) hprod
      refine ht.trans (hShort.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
      have hh:=mul_le_mul_of_nonneg_right (le_max_right ((C/δ)^3) 1) hz0.le
      simpa only [one_mul] using hh
  exact hStep.trans hFit

end Erdos1189
