module
public import Erdos1189.ExactOptionalAdjustment
public import Erdos1189.DivisorSupplyEventual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators

theorem validReservedChain_lt_half (a:ℝ) (L:List ℝ)
    (h:ValidReservedChain a L) : a<1/2 := by
  induction L generalizing a with
  | nil=>exact h.2
  | cons d ds ih=>exact h.1.trans (ih d h.2.2)

/-- Every actual reserved prime lies below the final endpoint for
large x (all fixed power exponents are strictly below 1/2). -/
theorem reserved_prime_upper_eventually (a:ℝ) (L:List ℝ)
    (ha:0<a) (hL:ValidReservedChain a L) :
    ∀ᶠ x:ℝ in atTop,∀ p∈reservedPrimeLabels x L,
      p.Prime ∧ (p:ℝ)≤finalBandEndpoint x := by
  induction L generalizing a with
  | nil=>
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx p hp
    have hu:0≤finalBandEndpoint x:=Real.sqrt_nonneg _
    have h:=(primeListInterval_mem (by linarith : 0≤finalBandEndpoint x/2) hu).mp
      ((Finset.mem_sort _).mp hp)
    exact ⟨h.1,h.2.2⟩
  | cons d ds ih=>
    obtain ⟨had,hd2,hds⟩:=hL
    have hd:=ha.trans had
    have hsep:=final_band_separation (validReservedChain_lt_half d ds hds)
    filter_upwards [eventually_gt_atTop (1:ℝ),hsep,ih d hd hds] with x hx hsep htail p hp
    change p∈(optionalBand (x^d)).sort++reservedPrimeLabels x ds at hp
    rcases List.mem_append.mp hp with hp|hp
    · have hu:0≤x^d:=Real.rpow_nonneg (by linarith) _
      have hh:= (primeListInterval_mem (by linarith : 0≤x^d/2) hu).mp
        ((Finset.mem_sort _).mp hp)
      exact ⟨hh.1,hh.2.2.trans (by linarith [Real.sqrt_nonneg (x/Real.log x)]:x^d≤finalBandEndpoint x)⟩
    · exact htail p hp

/-- The actual final endpoint is o(sqrt x), expressed as an eventual
comparison with every positive fixed multiple. -/
theorem final_endpoint_small_eventually (c:ℝ) (hc:0<c) :
    ∀ᶠ x:ℝ in atTop, finalBandEndpoint x≤c*x^(1/2:ℝ) := by
  have ht:∀ᶠ x:ℝ in atTop,1/c^2≤Real.log x:=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),ht] with x hx ht
  have hx0:0<x:=by linarith
  have hl:0<Real.log x:=Real.log_pos hx
  have hh:1≤Real.log x*c^2:=(div_le_iff₀ (sq_pos_of_pos hc)).mp ht
  have hquot:x/Real.log x≤c^2*x:=by
    apply (div_le_iff₀ hl).mpr
    have he:=mul_le_mul_of_nonneg_right hh hx0.le
    nlinarith only [he]
  have hs:=Real.sqrt_le_sqrt hquot
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le] at hs
  simpa only [finalBandEndpoint,Real.sqrt_eq_rpow] using hs

/-- Every genuinely selected reserved prime has enough distinct
actual base divisors, under the paper's common sqrt x cutoff. -/
theorem optional_prime_supply_eventually (δ:ℝ) (L:List ℝ)
    (hδ:0<δ) (hδ':δ<1/4) (hL:ValidReservedChain δ L) :
    ∀ᶠ x:ℝ in atTop,∀ p∈reservedPrimeLabels x L,
      p.Prime ∧ ⌊x^δ⌋₊<p ∧
      p-1≤(boundedBaseDivisors ⌊x^δ⌋₊ ⌊x^(1/2:ℝ)⌋₊).card ∧
      p≤⌊x^(1/2:ℝ)⌋₊ := by
  obtain ⟨c,hc,hSupply⟩:=divisor_supply_eventually δ hδ hδ'.le
  filter_upwards [eventually_gt_atTop (1:ℝ),hSupply,final_endpoint_small_eventually c hc,
    reserved_prime_upper_eventually δ L hδ hL,reserved_labels_separated_eventually δ L hδ hL,
    final_band_endpoint_eventually] with x hx hSupply hsmall hu hlow hfinal p hp
  have hpUpper:=hu p hp
  have hpLow:=hlow.2 p hp
  have hδfloor:(⌊x^δ⌋₊:ℝ)≤x^δ:=Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hgt:⌊x^δ⌋₊<p:=by exact_mod_cast hδfloor.trans_lt hpLow
  have hcap:p≤(boundedBaseDivisors ⌊x^δ⌋₊ ⌊x^(1/2:ℝ)⌋₊).card:=by
    exact_mod_cast hpUpper.2.trans (hsmall.trans hSupply)
  exact ⟨hpUpper.1,hgt,(Nat.sub_le _ _).trans hcap,Nat.le_floor (hpUpper.2.trans hfinal.1)⟩

/-- Base maximal powers, including all allowed extra levels, fit
the common sqrt x multiplier cutoff. Their ending rows have
one further smaller factor, so they also fit the full x cutoff. -/
theorem base_extra_bounds_eventually (δ:ℝ) (J:ℕ) (hδ:0<δ) (hδ':δ<1/4) :
    ∀ᶠ x:ℝ in atTop,
      max (2^J*⌊x^δ⌋₊) (⌊x^δ⌋₊*⌊x^δ⌋₊)≤⌊x^(1/2:ℝ)⌋₊ ∧
      max (2^J*⌊x^δ⌋₊) (⌊x^δ⌋₊*⌊x^δ⌋₊)*⌊x^δ⌋₊≤⌊x⌋₊ := by
  have hgap:0<(1/2:ℝ)-δ:=by linarith
  have hLarge:∀ᶠ x:ℝ in atTop,(2:ℝ)^J≤x^((1/2:ℝ)-δ):=
    (tendsto_rpow_atTop hgap).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hLarge] with x hx hLarge
  have hx0:0<x:=by linarith
  let Y:=⌊x^δ⌋₊
  let B:=max (2^J*Y) (Y*Y)
  have hY:(Y:ℝ)≤x^δ:=Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hB:(B:ℝ)≤x^(1/2:ℝ):=by
    dsimp [B]
    rw [Nat.cast_max,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul]
    apply max_le
    · calc
        _ ≤ x^((1/2:ℝ)-δ)*x^δ:=
          mul_le_mul hLarge hY (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
        _ = x^(1/2:ℝ):=by rw [←Real.rpow_add hx0];congr 1;ring
    · calc
        _ ≤ x^δ*x^δ:=mul_le_mul hY hY (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
        _ = x^(δ+δ):=(Real.rpow_add hx0 _ _).symm
        _ ≤ x^(1/2:ℝ):=Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hB1:B≤⌊x^(1/2:ℝ)⌋₊:=Nat.le_floor hB
  have hB2:B*Y≤⌊x⌋₊:=by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _ ≤ x^(1/2:ℝ)*x^δ:=mul_le_mul hB hY (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = x^(1/2+δ):=(Real.rpow_add hx0 _ _).symm
      _ ≤ x^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ = x:=Real.rpow_one _
  exact ⟨hB1,hB2⟩

end Erdos1189
