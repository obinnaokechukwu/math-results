module
public import Erdos1189.DivisorSupplyEventual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open Filter

theorem basePeriod_mono_dvd {Y Z:ℕ} (h:Y≤Z) : basePeriod Y∣basePeriod Z := by
  apply period_dvd
  intro n hn
  have h':=Finset.mem_Icc.mp hn
  exact dvd_basePeriod h'.1 (h'.2.trans h)

theorem boundedBaseDivisors_mono {Y Z X W:ℕ} (hY:Y≤Z) (hX:X≤W) :
    boundedBaseDivisors Y X⊆boundedBaseDivisors Z W := by
  intro d hd
  have h:=Finset.mem_filter.mp hd
  have hd':=Finset.mem_Icc.mp h.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'.1,hd'.2.trans hX⟩,
    h.2.trans (basePeriod_mono_dvd hY)⟩

/-- Scaling the already proved divisor theorem gives the same
linear-proportion supply at any fixed positive power cutoff.
This in particular provides the smaller switch-prime multipliers. -/
theorem divisor_supply_power_eventually (δ β:ℝ) (hδ:0<δ) (hβ:0<β) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ x:ℝ in atTop,
      c*x^β≤(boundedBaseDivisors ⌊x^δ⌋₊ ⌊x^β⌋₊).card := by
  let e:ℝ:=min (δ/(2*β)) (1/4)
  have he0:0<e:=lt_min (div_pos hδ (by positivity)) (by norm_num)
  have he1:e≤1/4:=min_le_right _ _
  have he2:2*β*e≤δ:=by
    have hh:=mul_le_mul_of_nonneg_left (min_le_left (δ/(2*β)) (1/4)) (by positivity : 0≤2*β)
    have he:2*β*(δ/(2*β))=δ:=by field_simp
    exact hh.trans_eq he
  obtain ⟨c,hc,hSupply⟩:=divisor_supply_eventually e he0 he1
  refine ⟨c,hc,?_⟩
  have ht:=tendsto_rpow_atTop (show 0<2*β by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually hSupply] with x hx hSupply
  have hx0:0<x:=by linarith
  have hpow : (x^(2*β))^(1/2:ℝ)=x^β:=by
    rw [←Real.rpow_mul hx0.le]
    congr 1
    ring
  have hsmall : (x^(2*β))^e≤x^δ:=by
    rw [←Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx.le he2
  rw [hpow] at hSupply
  have hmon:=Finset.card_le_card (boundedBaseDivisors_mono
    (Nat.floor_le_floor hsmall) (le_refl ⌊x^β⌋₊))
  exact hSupply.trans (by exact_mod_cast hmon)

/-- In particular the manuscript's cutoff x^(2μ) supplies at least
ceil(x^μ) distinct actual divisors for switch-prime control rows. -/
theorem switch_multiplier_supply (δ μ:ℝ) (hδ:0<δ) (hμ:0<μ) :
    ∀ᶠ x:ℝ in atTop,
      ⌈x^μ⌉₊≤(boundedBaseDivisors ⌊x^δ⌋₊ ⌊x^(2*μ)⌋₊).card := by
  obtain ⟨c,hc,hSupply⟩:=divisor_supply_power_eventually δ (2*μ) hδ (by positivity)
  have hlarge:∀ᶠ x:ℝ in atTop,max 1 (2/c)≤x^μ:=
    (tendsto_rpow_atTop hμ).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hSupply,hlarge] with x hx hSupply hlarge
  have hx0:0<x:=by linarith
  have h1:1≤x^μ:=(le_max_left _ _).trans hlarge
  have h2:2≤c*x^μ:=by
    have h:2/c≤x^μ:=(le_max_right _ _).trans hlarge
    have hh:2≤x^μ*c:=(div_le_iff₀ hc).mp h
    simpa [mul_comm] using hh
  have hsq:x^(2*μ)=(x^μ)^2:=by rw [←Real.rpow_mul_natCast hx0.le];congr 1;push_cast;ring
  have hstep : x^μ+1≤c*x^(2*μ):=by
    rw [hsq]
    have hh:=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le μ)
    nlinarith only [hh,h1]
  have hceil: (⌈x^μ⌉₊:ℝ)≤x^μ+1:= (Nat.ceil_lt_add_one (Real.rpow_nonneg hx0.le _)).le
  exact_mod_cast hceil.trans (hstep.trans hSupply)

end Erdos1189
