module
public import Erdos1189.ConcreteAuxiliaryCutoff
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter

/-- The true mandatory root multiplier list has at most one entry
per small prime and one optional-chain endpoint, hence at most Y+1. -/
theorem requiredRoot_card_le_Y (Y:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) :
    (requiredRootMultipliers Y O E).card≤Y+1 := by
  have hsub:Nat.primesLE Y⊆Finset.Icc 1 Y:=by
    intro p hp
    have h:=Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨h.2.one_lt.le,h.1⟩
  have hc: (Nat.primesLE Y).card≤Y:=by
    simpa using Finset.card_le_card hsub
  exact (requiredRoot_card_le Y O E).trans (Nat.add_le_add_right hc 1)

/-- The actual list of mandatory maximal-power root multipliers
fits the common sqrt x multiplier cutoff, uniformly over all
permitted binary prefixes and selected odd/optional prime sets. -/
theorem requiredRoot_cutoff_eventually (δ:ℝ) (J:ℕ) (L:List ℝ)
    (hδ:0<δ) (hδ':δ<1/4) (hL:ValidReservedChain δ L) :
    ∀ᶠ x:ℝ in atTop,
      ∀ b≤J,∀ (A O:Finset ℕ),(∀ p∈O,p∈reservedPrimeLabels x L) →
      ∀ d∈requiredRootMultipliers ⌊x^δ⌋₊ O (chosenAuxLevels ⌊x^δ⌋₊ b A),
        d≤⌊x^(1/2:ℝ)⌋₊ := by
  have hOpt:=optional_prime_supply_eventually δ L hδ hδ' hL
  have hBase:=base_extra_bounds_eventually δ J hδ hδ'
  filter_upwards [hOpt,hBase] with x hOpt hBase b hb A O hO d hd
  let Y:=⌊x^δ⌋₊
  let E:=chosenAuxLevels Y b A
  rcases Finset.mem_union.mp hd with hd|hd
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hd
    have hh:=Nat.mem_primesLE.mp hp
    let k:=if p=2 then b else if p∈A then 1 else 0
    have hk:k≤(if p=2 then b else 1):=by dsimp [k];split_ifs <;> omega
    have hE:E p=(basePeriod Y).factorization p+k:=by unfold E chosenAuxLevels;rw [ite_eq_left hp]
    have hpow:p^E p≤max (2^b*Y) (Y*Y):=by
      rw [hE]
      exact extra_maximal_power_bound hh.2 hh.1 b k hk
    have hbpow:2^b*Y≤2^J*Y:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    exact hpow.trans ((max_le_max hbpow le_rfl).trans hBase.1)
  · split at hd
    · rename_i hOn
      have he:=Finset.mem_singleton.mp hd
      rw [he]
      exact (hOpt _ (hO _ (Finset.max'_mem _ hOn))).2.2.2
    · simp at hd

end Erdos1189
