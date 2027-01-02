module
public import Erdos1189.GeometricPrimeBins
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset
open scoped BigOperators

noncomputable def binRoot (h m:ℕ) : ℝ := (m:ℝ)^(1/(h:ℝ))
noncomputable def binLevel (h m:ℕ) : ℕ := ⌊binRoot h m⌋₊

theorem binRoot_nonneg (h m:ℕ) :0≤binRoot h m:=by unfold binRoot;positivity

theorem binRoot_pow (h m:ℕ) (hh:0<h) : (binRoot h m)^h=(m:ℝ) := by
  have hhR:(h:ℝ)≠0:=by exact_mod_cast hh.ne'
  unfold binRoot
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _),one_div,inv_mul_cancel₀ hhR,Real.rpow_one]

theorem binLevel_pow_le (h m:ℕ) (hh:0<h) : (binLevel h m)^h≤m := by
  have hF: (binLevel h m:ℝ)≤binRoot h m:=Nat.floor_le (binRoot_nonneg h m)
  have hP:=pow_le_pow_left₀ (Nat.cast_nonneg (binLevel h m)) hF h
  rw [binRoot_pow h m hh] at hP
  exact_mod_cast hP

theorem binRoot_pos (h m:ℕ) (hm:0<m) :0<binRoot h m:=by
  unfold binRoot
  exact Real.rpow_pos_of_pos (by exact_mod_cast hm) _

theorem binLevel_pos (h m:ℕ) (hh:0<h) (hm:0<m) :0<binLevel h m:=by
  have hR:1≤binRoot h m:=by
    unfold binRoot
    exact Real.one_le_rpow (by exact_mod_cast (show 1≤m by omega)) (by positivity)
  have hF:1≤binLevel h m:=Nat.le_floor (by simpa using hR)
  exact hF

/-- Finite Bernoulli bound for the loss on rounding a root down. -/
theorem bin_power_loss (z:ℝ) (hz:0≤z) (hz1:z≤1) (h:ℕ) : 1-z^h≤(h:ℝ)*(1-z) := by
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [pow_succ,Nat.cast_succ]
    have hp:z^h≤1:=pow_le_one₀ hz hz1
    have hh:=mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hz1)
    nlinarith

/-- Literal cardinality lost in rounding m to a perfect h-th power.
This is the manuscript's O_h(m^{-1/h}) relative loss. -/
theorem bin_rounding_relative_loss (h m:ℕ) (hh:0<h) (hm:0<m) :
    (m:ℝ)-(binLevel h m:ℝ)^h≤(h:ℝ)/binRoot h m*(m:ℝ) := by
  let r:=binRoot h m
  let z:ℝ:=(binLevel h m:ℝ)/r
  have hr:0<r:=binRoot_pos h m hm
  have hF:(binLevel h m:ℝ)≤r:=Nat.floor_le hr.le
  have hF':r<(binLevel h m:ℝ)+1:=Nat.lt_floor_add_one r
  have hz:0≤z:=by unfold z;positivity
  have hz1:z≤1:=(div_le_iff₀ hr).mpr (by simpa using hF)
  have hZ:1-z≤1/r:=by
    unfold z
    apply (sub_le_iff_le_add).mpr
    rw [←add_div]
    exact (le_div_iff₀ hr).mpr (by simpa only [add_comm,one_mul] using hF'.le)
  have hLoss:1-z^h≤(h:ℝ)/r:=(bin_power_loss z hz hz1 h).trans (by
    simpa only [div_eq_mul_inv,one_div,one_mul] using mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg h))
  have hrP:r^h=(m:ℝ):=binRoot_pow h m hh
  have hProd:=mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg m)
  have he:z^h*(m:ℝ)=(binLevel h m:ℝ)^h:=by
    unfold z
    rw [div_pow,hrP]
    exact div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
  rw [sub_mul,one_mul,he] at hProd
  exact hProd

/-- Actual retained prime set: an arbitrary fixed exact h-th-power
subset of every surviving bin. Choice retains the original labels. -/
noncomputable def roundedBin (h:ℕ) (hh:0<h) (B:Finset ℕ) : Finset ℕ :=
  Classical.choose (exists_subset_card_eq (binLevel_pow_le h B.card hh))

theorem roundedBin_subset (h:ℕ) (hh:0<h) (B:Finset ℕ) : roundedBin h hh B⊆B :=
  (Classical.choose_spec (exists_subset_card_eq (binLevel_pow_le h B.card hh))).1

theorem roundedBin_card (h:ℕ) (hh:0<h) (B:Finset ℕ) :
    (roundedBin h hh B).card=(binLevel h B.card)^h :=
  (Classical.choose_spec (exists_subset_card_eq (binLevel_pow_le h B.card hh))).2

/-- Exactly l^h distinct original primes, indexed by the actual length-h
codewords. This is the p label for the later physical construction. -/
noncomputable def roundedBinCodeEquiv (h:ℕ) (hh:0<h) (B:Finset ℕ) :
    (Fin h→Fin (binLevel h B.card))≃↥(roundedBin h hh B) :=
  Fintype.equivOfCardEq (by simp [roundedBin_card])

theorem roundedBin_loss_card (h:ℕ) (hh:0<h) (B:Finset ℕ) (hB:B.Nonempty) :
    ((B\roundedBin h hh B).card:ℝ)≤(h:ℝ)/binRoot h B.card*(B.card:ℝ) := by
  rw [card_sdiff_of_subset (roundedBin_subset h hh B),Nat.cast_sub (card_le_card (roundedBin_subset h hh B)),
    roundedBin_card,Nat.cast_pow]
  exact bin_rounding_relative_loss h B.card hh (card_pos.mpr hB)

end Erdos1189
