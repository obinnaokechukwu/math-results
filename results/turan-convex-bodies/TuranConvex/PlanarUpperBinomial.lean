module
public import TuranConvex.Interface
public import TuranConvex.PlanarUpperSlope
import all TuranConvex.PlanarUpperSlope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import all TuranConvex.Interface

public section
open MeasureTheory
open scoped BigOperators
namespace TuranConvex

theorem planarUpper_binomial_interval (k : ℕ) (hk : 0 < k) (hk' : k ≤ 6)
    (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/3) :
    planarUpperBinomialPartial k v ≤ ((1-v)^k)⁻¹ ∧
      ((1-v)^k)⁻¹ ≤ planarUpperBinomialPartial k v + planarUpperBinomialRemainder k := by
  let c := fun j : ℕ ↦ (k + j - 1).choose j
  let a := fun j : ℕ ↦ (c j : ℝ) * v^j
  let ρ := ((k : ℝ)+33)/102
  let C := (((k+32).choose 33 : ℕ) : ℝ) * (1/3 : ℝ)^33
  have hsub (j : ℕ) : j + (k-1) = k+j-1 := by omega
  have hsym (j : ℕ) : c j = (j+(k-1)).choose (k-1) := by
    change (k+j-1).choose j = _
    rw [← hsub j]
    exact Nat.choose_symm_add
  have hvN : ‖v‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hv]; linarith
  have hs : HasSum a (((1-v)^k)⁻¹) := by
    have h := hasSum_choose_mul_geometric_of_norm_lt_one (k-1) hvN
    have hk' : (k-1)+1 = k := by omega
    rw [hk', one_div] at h
    simpa only [a, hsym] using h
  have hn (j : ℕ) : 0 ≤ a j := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv _)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkR' : (k : ℝ) ≤ 6 := by exact_mod_cast hk'
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ]; dsimp [ρ]; linarith
  have hrec (j : ℕ) : (c j : ℝ) * ((k : ℝ)+j) = (c (j+1) : ℝ) * ((j:ℝ)+1) := by
    have h := Nat.choose_mul_succ_eq (j+(k-1)) (k-1)
    have hleft : j+(k-1)+1 = k+j := by omega
    have hright : j+(k-1)+1-(k-1) = j+1 := by omega
    have hindex : j+(k-1)+1 = (j+1)+(k-1) := by omega
    have hh : (j+(k-1)).choose (k-1) * (k+j) =
        ((j+1)+(k-1)).choose (k-1) * (j+1) := by
      calc
        _ = (j+(k-1)).choose (k-1) * (j+(k-1)+1) :=
          congrArg (fun n : ℕ ↦ (j+(k-1)).choose (k-1) * n) hleft.symm
        _ = ((j+(k-1)+1).choose (k-1)) * (j+(k-1)+1-(k-1)) := h
        _ = _ := by rw [hright, hindex]
    rw [hsym j, hsym (j+1)]
    exact_mod_cast hh
  have hstep (j : ℕ) (hj : 33 ≤ j) : a (j+1) ≤ a j * ρ := by
    have hjR : (33 : ℝ) ≤ j := by exact_mod_cast hj
    have hratio : ((k : ℝ)+j) * v ≤ ((j:ℝ)+1)*ρ := calc
      _ ≤ ((k : ℝ)+j) * (1/3) := mul_le_mul_of_nonneg_left hv' (by positivity)
      _ ≤ _ := by
        dsimp [ρ]
        nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hjR)]
    have hscale : a (j+1) * ((j:ℝ)+1) = a j * (((k:ℝ)+j)*v) := by
      dsimp [a]
      rw [pow_succ]
      calc
        _ = ((c (j+1) : ℝ) * ((j:ℝ)+1)) * (v^j*v) := by ring
        _ = _ := by rw [← hrec j]; ring
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
    rw [hscale]
    calc
      a j * (((k:ℝ)+j)*v) ≤ a j * (((j:ℝ)+1)*ρ) :=
        mul_le_mul_of_nonneg_left hratio (hn j)
      _ = a j * ρ * ((j:ℝ)+1) := by ring
  have h33 : a 33 ≤ C := by
    dsimp [a, c, C]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' 33) (Nat.cast_nonneg _)
  have hgeo (n : ℕ) : a (n+33) ≤ C*ρ^n := by
    induction n with
    | zero => simpa only [zero_add, pow_zero, mul_one] using h33
    | succ n ih =>
      rw [show n+1+33 = n+33+1 by omega, pow_succ, ← mul_assoc]
      exact (hstep (n+33) (by omega)).trans (mul_le_mul_of_nonneg_right ih hρ)
  have htail : Summable (fun n ↦ a (n+33)) := (summable_nat_add_iff 33).mpr hs.summable
  have hgeom := (hasSum_geometric_of_norm_lt_one hρ').mul_left C
  have hnonneg : 0 ≤ ∑' n, a (n+33) := tsum_nonneg (fun n ↦ hn (n+33))
  have hupper : (∑' n, a (n+33)) ≤ planarUpperBinomialRemainder k := by
    have h := htail.tsum_le_tsum hgeo hgeom.summable
    rw [hgeom.tsum_eq] at h
    simpa only [planarUpperBinomialRemainder, div_eq_mul_inv, C, ρ] using h
  have hsplit := hs.summable.sum_add_tsum_nat_add 33
  rw [hs.tsum_eq] at hsplit
  change planarUpperBinomialPartial k v + (∑' n, a (n+33)) = ((1-v)^k)⁻¹ at hsplit
  constructor
  · linarith
  · linarith

theorem planarUpper_moment_exact_tail (k m : ℕ) (hkm : m+1 < k) :
    IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Ioi (3 : ℝ)) volume ∧
    (∫ s in Set.Ioi (3 : ℝ), s^m/(planarStarSlopeSupport s)^k) =
      (2 : ℝ)^k / ((3 : ℝ)^(k-m-1) * ((k-m-1 : ℕ) : ℝ)) := by
  let n := k-m-1
  let α : ℝ := -((n:ℝ)+1)
  have hn : 0 < n := by dsimp [n]; omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hk : k = m+(n+1) := by dsimp [n]; omega
  have hα : α < -1 := by dsimp [α]; linarith
  have h3 : (0:ℝ)<3 := by norm_num
  have hpt : Set.EqOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k)
      (fun s : ℝ ↦ (2:ℝ)^k * s^α) (Set.Ioi (3:ℝ)) := by
    intro s hs
    have hgt : 3 < s := hs
    have hp : 0 < s := h3.trans hgt
    have he : planarStarSlopeSupport s = s/2 := by
      unfold planarStarSlopeSupport
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right hgt.not_ge]
    have hpow : s^α = (s^(n+1))⁻¹ := by
      dsimp [α]
      rw [Real.rpow_neg hp.le, ← Nat.cast_succ, Real.rpow_natCast]
    change s^m/(planarStarSlopeSupport s)^k = (2:ℝ)^k * s^α
    rw [he, hpow, div_pow, div_div_eq_mul_div, mul_comm (s^m) ((2:ℝ)^k), mul_div_assoc]
    congr 1
    rw [hk, pow_add]
    field_simp [pow_ne_zero _ hp.ne']
  have hI := (integrableOn_Ioi_rpow_of_lt hα h3).const_mul ((2:ℝ)^k)
  refine ⟨(integrableOn_congr_fun hpt measurableSet_Ioi).mpr hI, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_Ioi_rpow_of_lt hα h3]
  have he : α+1 = -(n:ℝ) := by dsimp [α]; ring
  rw [he, Real.rpow_neg h3.le, Real.rpow_natCast, neg_div_neg_eq]
  change (2:ℝ)^k * ((3^n)⁻¹ / (n:ℝ)) = (2:ℝ)^k / (3^n * (n:ℝ))
  simp only [div_eq_mul_inv, mul_inv]

end TuranConvex
