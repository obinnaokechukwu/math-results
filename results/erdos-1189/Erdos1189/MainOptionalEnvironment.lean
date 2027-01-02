module
public import Erdos1189.RootMultiplierBounds
public import Erdos1189.SelectedOptionalSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators

/-- A single eventual collection of actual optional-scale facts,
with one fixed reserved exponent chain and one fixed binary
prefix bound. These are the exact arithmetic inputs to the main
physical trace theorem, derived from actual PNT and divisor supply. -/
theorem main_optional_environment (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
    ∃ J:ℕ,∀ᶠ z:ℝ in atTop,
      let Y:=⌊z^δ⌋₊
      let X:=⌊z^(1/2:ℝ)⌋₊
      let x:=⌊z⌋₊
      let reserved:=(reservedPrimeLabels z L).toFinset
      2≤Y ∧
      (∀ p∈reserved,p.Prime ∧ Y<p ∧ p≤X ∧
        p-1≤(boundedBaseDivisors Y X).card) ∧
      (∀ extra≤J,max (2^extra*Y) (Y*Y)*Y≤x) ∧
      X*X≤x ∧
      (∀ extra≤J,∀ A O:Finset ℕ,O⊆reserved→
        ∀ d∈requiredRootMultipliers Y O (chosenAuxLevels Y extra A),d≤X) ∧
      (∀ e:ℝ,e≤1/2→⌊z^e⌋₊≤X) ∧
      (∀ gap:ℕ,(gap:ℝ)≤z/(8*(Real.log z)^2)→
        ∃ extra≤J,∃ A O:Finset ℕ,A⊆oddPrimeExtras Y ∧ O⊆reserved ∧
          extra+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=gap) := by
  obtain ⟨L,hL,hF,J,hAdjust⟩:=optional_set_adjustment δ forbidden hδ hδ'
  refine ⟨L,hL,hF,J,?_⟩
  have hOpt:=optional_prime_supply_eventually δ L hδ hδ' hL
  have hBase:=base_extra_bounds_eventually δ J hδ hδ'
  have hRoot:=requiredRoot_cutoff_eventually δ J L hδ hδ' hL
  have hY:∀ᶠ z:ℝ in atTop,2≤z^δ:=(tendsto_rpow_atTop hδ).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hY,hOpt,hBase,hRoot,hAdjust] with z hz hY hOpt hBase hRoot hAdjust
  let Y:=⌊z^δ⌋₊
  let X:=⌊z^(1/2:ℝ)⌋₊
  let reserved:=(reservedPrimeLabels z L).toFinset
  have hz0:0<z:=by linarith
  have hSmall:2≤Y:=Nat.le_floor (by simpa only [Nat.cast_ofNat] using hY)
  refine ⟨hSmall,?_ ,?_ ,?_ ,?_ ,?_ ,hAdjust⟩
  · intro p hp
    have h:=hOpt p (List.mem_toFinset.mp hp)
    exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩
  · intro extra he
    have hh:2^extra*Y≤2^J*Y:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
    exact (Nat.mul_le_mul_right _ (max_le_max hh le_rfl)).trans hBase.2
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    have hX:(X:ℝ)≤z^(1/2:ℝ):=Nat.floor_le (Real.rpow_nonneg hz0.le _)
    calc
      _ ≤ z^(1/2:ℝ)*z^(1/2:ℝ):=mul_le_mul hX hX (Nat.cast_nonneg _) (Real.rpow_nonneg hz0.le _)
      _ = z^(1/2+1/2:ℝ):=(Real.rpow_add hz0 _ _).symm
      _ = z:=by norm_num
  · intro extra he A O hO
    exact hRoot extra he A O (fun p hp=>List.mem_toFinset.mp (hO hp))
  · intro e he
    exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hz.le he)

end Erdos1189
