module
public import Erdos1189.ChosenAuxLevels
public import Erdos1189.OptionalPhysicalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter

/-- Actual upper cutoff for every auxiliary ending row, using
literal base multipliers and literal reserved predecessor choices.
The terminal rows retain their separately verified cutoff. -/
theorem concrete_auxiliary_cutoff (Y X Z b:ℕ) (A O C:Finset ℕ)
    (D:ConcreteEndingData Y X O C (chosenAuxLevels Y b A))
    (hO:∀ p∈O,p.Prime ∧ Y<p ∧ p≤X)
    (hC:∀ p∈C,p.Prime)
    (hBound:max (2^b*Y) (Y*Y)*Y≤Z)
    (hSquare:X*X≤Z)
    (T:Finset ℕ) (hT:∀ r∈T,r≤Z) :
    ∀ n∈D.augmented T,n≤Z := by
  let E:=chosenAuxLevels Y b A
  let N:=concreteAmbientPeriod Y O C E
  let S:=concreteAuxPrimes Y O
  have hPrime:∀ p∈S∪C,p.Prime:=by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact concreteAuxPrime Y O (fun p hp=>(hO p hp).1) p hp
    · exact hC p hp
  have hfac (p:ℕ) (hp:p∈S):N.factorization p=E p:=by
    change (physicalPrimePeriod (S∪C) E).factorization p=E p
    rw [physicalPrimePeriod_factorization _ E hPrime,ite_eq_left (Finset.mem_union_left _ hp)]
  intro n hn
  rcases Finset.mem_union.mp hn with hn|hn
  · exact hT n hn
  · obtain ⟨j,_,hnj⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hnj
    let p:=digitAlphabet N (D.e j)
    let k:=digitLevel N (D.e j)
    have hp:p.Prime:=digit_prime N (D.e j)
    have hk:0<k:=digitLevel_pos N (D.e j)
    have hpS:p∈S:=D.aux_mem j
    have hkE:k≤E p:=(digitLevel_le N (D.e j)).trans_eq (hfac p hpS)
    change p^k*d≤Z
    by_cases hpY:p≤Y
    · have hpBase:p∈Nat.primesLE Y:=Nat.mem_primesLE.mpr ⟨hpY,hp⟩
      have hD:=D.base_multiplier j hpY
      rw [hD] at hd
      have hdY:d≤Y:=(Finset.mem_Icc.mp hd).2.trans ((Nat.sub_le _ _).trans hpY)
      let z:=if p=2 then b else if p∈A then 1 else 0
      have hz:z ≤ (if p=2 then b else 1):=by dsimp [z];split_ifs <;> omega
      have hE:E p=(basePeriod Y).factorization p+z:=by
        unfold E chosenAuxLevels
        rw [ite_eq_left hpBase]
      have hmax:p^E p≤max (2^b*Y) (Y*Y):=by rw [hE];exact extra_maximal_power_bound hp hpY b z hz
      have hpow:p^k≤p^E p:=Nat.pow_le_pow_right hp.pos hkE
      exact (Nat.mul_le_mul (hpow.trans hmax) hdY).trans hBound
    · have hpO:p∈O:=(Finset.mem_union.mp hpS).resolve_left
        (fun h=>hpY (Nat.mem_primesLE.mp h).1)
      have hpX:p≤X:=(hO p hpO).2.2
      have hE:E p=1:=chosenAuxLevels_new Y b A p (fun h=>hpY (Nat.mem_primesLE.mp h).1)
      have hk1:k=1:=by rw [hE] at hkE;omega
      have hdX:d≤X:=by
        rcases D.opt_multiplier j d hd (Nat.lt_of_not_ge hpY) with hbase|hprev
        · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hbase).1).2
        · exact (hO d (optional_predecessor_mem hprev).1).2.2
      rw [hk1,pow_one]
      exact (Nat.mul_le_mul hpX hdX).trans hSquare

/-- On the actual asymptotic scales, every selected optional prime,
base ending modulus, and reserved-prime ending modulus satisfies x.
This is the physical cutoff counterpart to the exact cost theorem. -/
theorem concrete_auxiliary_cutoff_eventually (δ:ℝ) (J:ℕ) (L:List ℝ)
    (hδ:0<δ) (hδ':δ<1/4) (hL:ValidReservedChain δ L) :
    ∀ᶠ x:ℝ in atTop,
      ∀ b≤J,∀ (A O C:Finset ℕ),
      (∀ p∈O,p∈reservedPrimeLabels x L) →
      (∀ p∈C,p.Prime) →
      ∀ D:ConcreteEndingData ⌊x^δ⌋₊ ⌊x^(1/2:ℝ)⌋₊ O C
        (chosenAuxLevels ⌊x^δ⌋₊ b A),
      ∀ T:Finset ℕ,(∀ n∈T,n≤⌊x⌋₊) →
      ∀ n∈D.augmented T,n≤⌊x⌋₊ := by
  have hOpt:=optional_prime_supply_eventually δ L hδ hδ' hL
  have hBase:=base_extra_bounds_eventually δ J hδ hδ'
  filter_upwards [eventually_gt_atTop (1:ℝ),hOpt,hBase] with x hx hOpt hBase b hb A O C hO hC D T hT
  have hx0:0<x:=by linarith
  let Y:=⌊x^δ⌋₊
  let X:=⌊x^(1/2:ℝ)⌋₊
  have hBound:max (2^b*Y) (Y*Y)*Y≤⌊x⌋₊:=by
    have hh:2^b*Y≤2^J*Y:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    exact (Nat.mul_le_mul_right _ (max_le_max hh le_rfl)).trans hBase.2
  have hSq:X*X≤⌊x⌋₊:=by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    have hX:(X:ℝ)≤x^(1/2:ℝ):=Nat.floor_le (Real.rpow_nonneg hx0.le _)
    calc
      _ ≤ x^(1/2:ℝ)*x^(1/2:ℝ):=mul_le_mul hX hX (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = x^(1/2+1/2:ℝ):=(Real.rpow_add hx0 _ _).symm
      _ = x:=by norm_num
  refine concrete_auxiliary_cutoff Y X ⌊x⌋₊ b A O C D ?_ hC hBound hSq T hT
  intro p hp
  have h:=hOpt p (hO p hp)
  exact ⟨h.1,h.2.1,h.2.2.2⟩

end Erdos1189
