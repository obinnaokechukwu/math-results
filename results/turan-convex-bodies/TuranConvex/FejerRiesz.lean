module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.ReciprocalPolynomial
import TuranConvex.CircleParity

public section
open scoped ComplexOrder

namespace TuranConvex

open Polynomial Classical

private theorem reciprocalConj_involutive : Function.Involutive reciprocalConj := by
  intro z
  simp [reciprocalConj, star_inv₀]

private theorem reciprocalConj_norm (z : ℂ) : ‖reciprocalConj z‖ = ‖z‖⁻¹ := by
  simp [reciprocalConj, norm_inv]

private noncomputable def reciprocalSelectionCount (s : Multiset ℂ) (z : ℂ) : ℕ :=
  if ‖z‖ < 1 then s.count z else if ‖z‖ = 1 then s.count z / 2 else 0

private noncomputable def reciprocalSelection (s : Multiset ℂ) : Multiset ℂ :=
  s.toFinset.val.bind (fun z ↦ Multiset.replicate (reciprocalSelectionCount s z) z)

private theorem reciprocalSelection_count (s : Multiset ℂ) (z : ℂ) :
    (reciprocalSelection s).count z = reciprocalSelectionCount s z := by
  unfold reciprocalSelection
  rw [Multiset.count_bind]
  change (∑ a ∈ s.toFinset, (Multiset.replicate (reciprocalSelectionCount s a) a).count z) =
    reciprocalSelectionCount s z
  by_cases hz : z ∈ s.toFinset
  · rw [Finset.sum_eq_single_of_mem z hz (fun a _ ha ↦ by simp [Multiset.count_replicate, ha])]
    simp
  · have hcount : s.count z = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hz)
    rw [show reciprocalSelectionCount s z = 0 by simp [reciprocalSelectionCount, hcount]]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ z := fun h ↦ hz (h ▸ ha)
    simp [Multiset.count_replicate, hne]

private theorem reciprocalConj_unit_fixed {z : ℂ} (hz : ‖z‖ = 1) : reciprocalConj z = z := by
  unfold reciprocalConj
  rw [Complex.inv_eq_conj (by simpa [Complex.star_def] using hz)]
  simp

private theorem reciprocalSelection_count_pair (s : Multiset ℂ)
    (hzero : (0 : ℂ) ∉ s)
    (hpair : ∀ z : ℂ, z ≠ 0 → s.count (reciprocalConj z) = s.count z)
    (heven : ∀ z : ℂ, ‖z‖ = 1 → Even (s.count z)) (z : ℂ) :
    reciprocalSelectionCount s z + reciprocalSelectionCount s (reciprocalConj z) = s.count z := by
  by_cases hnz : z = 0
  · subst z
    have hz : s.count (0 : ℂ) = 0 := Multiset.count_eq_zero_of_notMem hzero
    simp [reciprocalSelectionCount, reciprocalConj, hz]
  · have hp : 0 < ‖z‖ := norm_pos_iff.mpr hnz
    rcases lt_trichotomy ‖z‖ 1 with hin | heq | hout
    · have hout' : 1 < ‖reciprocalConj z‖ := by
        rw [reciprocalConj_norm]
        exact (one_lt_inv₀ hp).mpr hin
      simp [reciprocalSelectionCount, hin, not_lt_of_ge hout'.le, ne_of_gt hout']
    · rw [reciprocalConj_unit_fixed heq]
      simp only [reciprocalSelectionCount, heq, lt_irrefl, ite_false, ite_true]
      obtain ⟨n, h⟩ := heven z heq
      omega
    · have hin' : ‖reciprocalConj z‖ < 1 := by
        rw [reciprocalConj_norm]
        exact (inv_lt_one₀ hp).mpr hout
      simp [reciprocalSelectionCount, hin', not_lt_of_ge hout.le, ne_of_gt hout, hpair z hnz]

open Classical in
/-- Split nonzero reciprocal-conjugate root orbits, choosing inside roots and half the unit roots. -/
theorem split_reciprocal_root_multiset (s : Multiset ℂ)
    (hzero : (0 : ℂ) ∉ s)
    (hpair : ∀ z : ℂ, z ≠ 0 → s.count (reciprocalConj z) = s.count z)
    (heven : ∀ z : ℂ, ‖z‖ = 1 → Even (s.count z)) :
    ∃ t : Multiset ℂ, (0 : ℂ) ∉ t ∧ (∀ z ∈ t, ‖z‖ ≤ 1) ∧
      s = t + t.map reciprocalConj ∧ 2 * t.card = s.card := by
  let t := reciprocalSelection s
  have hcount (z : ℂ) : t.count z = reciprocalSelectionCount s z :=
    reciprocalSelection_count s z
  have hsplit : s = t + t.map reciprocalConj := by
    apply Multiset.ext.mpr
    intro z
    rw [Multiset.count_add]
    have hmap := Multiset.count_map_eq_count' reciprocalConj t
      reciprocalConj_involutive.injective (reciprocalConj z)
    rw [reciprocalConj_involutive z] at hmap
    rw [hmap, hcount, hcount]
    exact (reciprocalSelection_count_pair s hzero hpair heven z).symm
  refine ⟨t, ?_, ?_, hsplit, ?_⟩
  · apply Multiset.count_eq_zero.mp
    simp [hcount, reciprocalSelectionCount, Multiset.count_eq_zero_of_notMem hzero]
  · intro z hz
    by_contra! hout
    have hcnt : t.count z = 0 := by
      simp [hcount, reciprocalSelectionCount, not_lt_of_ge hout.le, ne_of_gt hout]
    exact Multiset.count_eq_zero.mp hcnt hz
  · have h := congrArg Multiset.card hsplit
    simp only [Multiset.card_add, Multiset.card_map] at h
    omega

/-- The shifted polynomial splits into a degree-m factor and its conjugate reverse up to a scalar. -/
theorem fejerRiesz_shifted_factor_up_to_constant (p : Polynomial ℂ) (m : ℕ)
    (hp : p ≠ 0) (hd : p.natDegree = 2 * m)
    (hc : ∀ j : ℕ, j ≤ 2 * m → p.coeff j = star (p.coeff (2 * m - j)))
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ p.eval z / z ^ m) :
    ∃ q : Polynomial ℂ, q.Monic ∧ q.natDegree = m ∧ q.coeff 0 ≠ 0 ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ p = Polynomial.C κ * (q * (q.map (starRingEnd ℂ)).reverse) := by
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hc 0 (Nat.zero_le _), Nat.sub_zero, ← hd, ← leadingCoeff]
    exact star_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  have hzero : (0 : ℂ) ∉ p.roots := by
    intro h
    have hr := (mem_roots hp).mp h
    exact hp0 (by simpa only [IsRoot.def, ← coeff_zero_eq_eval_zero] using hr)
  have hpair (z : ℂ) (hz : z ≠ 0) :
      p.roots.count (reciprocalConj z) = p.roots.count z := by
    rw [count_roots, count_roots]
    exact rootMultiplicity_reciprocal_conj_of_hermitian_coeff p m hd hc z hz
  have heven (z : ℂ) (hz : ‖z‖ = 1) : Even (p.roots.count z) := by
    rw [count_roots]
    exact circle_rootMultiplicity_even p hp m hpos z hz
  obtain ⟨t, ht0, _, hsplit, htcard⟩ := split_reciprocal_root_multiset p.roots hzero hpair heven
  let q : Polynomial ℂ := (t.map (fun a : ℂ ↦ X - C a)).prod
  let r := (q.map (starRingEnd ℂ)).reverse
  have hqM : q.Monic := monic_multiset_prod_of_monic t _ (fun a _ ↦ monic_X_sub_C a)
  have hqroots : q.roots = t := roots_multiset_prod_X_sub_C t
  have hq0 : q.coeff 0 ≠ 0 := by
    intro he
    apply ht0
    rw [← hqroots, mem_roots hqM.ne_zero, IsRoot.def]
    simpa only [← coeff_zero_eq_eval_zero] using he
  have hqdeg : q.natDegree = m := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card]
    have hcdeg := (IsAlgClosed.splits p).natDegree_eq_card_roots
    omega
  have hqmap : q.map (starRingEnd ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff star_injective).mpr hqM.ne_zero
  have hr : r ≠ 0 := fun h ↦ hqmap (reverse_eq_zero.mp h)
  have hrr : r.roots = t.map reciprocalConj := by
    apply Multiset.ext.mpr
    intro z
    have hτ := Multiset.count_map_eq_count' reciprocalConj t
      reciprocalConj_involutive.injective (reciprocalConj z)
    rw [reciprocalConj_involutive z] at hτ
    rw [hτ, ← hqroots, count_roots, count_roots]
    by_cases hz : z = 0
    · subst z
      have hr0 : ¬ r.IsRoot 0 := by
        rw [IsRoot.def, ← coeff_zero_eq_eval_zero]
        change (q.map (starRingEnd ℂ)).reverse.coeff 0 ≠ 0
        rw [coeff_zero_reverse]
        exact leadingCoeff_ne_zero.mpr hqmap
      have hq0root : ¬ q.IsRoot 0 := by simpa only [IsRoot.def, ← coeff_zero_eq_eval_zero] using hq0
      rw [show reciprocalConj 0 = 0 by simp [reciprocalConj],
        rootMultiplicity_eq_zero hr0, rootMultiplicity_eq_zero hq0root]
    · have hReversal := reverse_rootMultiplicity_inv (q.map (starRingEnd ℂ)) z⁻¹ (inv_ne_zero hz)
      have hMap := eq_rootMultiplicity_map (p := q) (f := starRingEnd ℂ)
        star_injective (reciprocalConj z)
      have hConj : (starRingEnd ℂ) (reciprocalConj z) = z⁻¹ := by
        simp [reciprocalConj]
      simpa [r, inv_inv, hConj] using hReversal.trans (by simpa [hConj] using hMap.symm)
  have hqr : q * r ≠ 0 := mul_ne_zero hqM.ne_zero hr
  have hroots : (q * r).roots = p.roots := by rw [roots_mul hqr, hqroots, hrr, ← hsplit]
  let κ := p.leadingCoeff / (q * r).leadingCoeff
  have hlc : (q * r).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hqr
  have hpLC : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  refine ⟨q, hqM, hqdeg, hq0, κ, div_ne_zero hpLC hlc, ?_⟩
  change p = C κ * (q * r)
  calc
    p = C p.leadingCoeff * (p.roots.map (X - C ·)).prod := (IsAlgClosed.splits p).eq_prod_roots
    _ = C κ * (C (q * r).leadingCoeff * (p.roots.map (X - C ·)).prod) := by
      rw [← mul_assoc, ← C.map_mul, div_mul_cancel₀ _ hlc]
    _ = C κ * (q * r) := by
      congr 1
      rw [← hroots]
      exact (IsAlgClosed.splits (q * r)).eq_prod_roots.symm

private noncomputable def factorUnitSample (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

private theorem factorUnitSample_den_ne (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 := by
  intro hz
  have hc := congrArg Complex.re hz
  simp [Complex.sub_re, Complex.mul_re] at hc

private theorem factorUnitSample_norm (t : ℝ) : ‖factorUnitSample t‖ = 1 := by
  have hconj : (starRingEnd ℂ) (1 - (t : ℂ) * Complex.I) = 1 + (t : ℂ) * Complex.I := by
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hnorm : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ = ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
    rw [← hconj, Complex.norm_conj]
  rw [factorUnitSample, norm_div, hnorm, div_self]
  exact norm_ne_zero_iff.mpr (factorUnitSample_den_ne t)

private theorem factorUnitSample_injective : Function.Injective factorUnitSample := by
  intro x y h
  unfold factorUnitSample at h
  have hprod := (div_eq_div_iff (factorUnitSample_den_ne x) (factorUnitSample_den_ne y)).mp h
  have hdiff : 2 * Complex.I * ((x : ℂ) - (y : ℂ)) = 0 := by
    calc
      _ = (1 + (x : ℂ) * Complex.I) * (1 - (y : ℂ) * Complex.I) -
          (1 + (y : ℂ) * Complex.I) * (1 - (x : ℂ) * Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  have hn : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hn))

private theorem exists_unit_nonroot (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval z ≠ 0 := by
  by_contra! h
  have hsub : Set.range factorUnitSample ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨t, rfl⟩
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots hp).mpr (h _ (factorUnitSample_norm t))
  exact (Set.infinite_range_of_injective factorUnitSample_injective).not_finite
    (p.roots.toFinset.finite_toSet.subset hsub)

private theorem conjugate_reverse_eval_on_unit (q : Polynomial ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    (q.map (starRingEnd ℂ)).reverse.eval z = z ^ q.natDegree * star (q.eval z) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let inst := invertibleOfNonzero (inv_ne_zero hn)
  have he := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ (q.map (starRingEnd ℂ))
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, natDegree_map_eq_of_injective star_injective,
    eval_map, Complex.inv_eq_conj hz, eval₂_hom] at he
  have he' : (q.map (starRingEnd ℂ)).reverse.eval z * (z⁻¹) ^ q.natDegree =
      star (q.eval z) := by simpa [Complex.inv_eq_conj hz] using he
  calc
    _ = ((q.map (starRingEnd ℂ)).reverse.eval z * (z⁻¹) ^ q.natDegree) * z ^ q.natDegree := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, mul_one]
    _ = _ := by rw [he', mul_comm]

/-- Exact squared-modulus realization of the shifted Laurent polynomial on the unit circle. -/
theorem fejerRiesz_shifted_factor (p : Polynomial ℂ) (m : ℕ)
    (hd : p.natDegree = 2 * m)
    (hc : ∀ j : ℕ, j ≤ 2 * m → p.coeff j = star (p.coeff (2 * m - j)))
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ p.eval z / z ^ m) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ m ∧
      ∀ z : ℂ, ‖z‖ = 1 → p.eval z / z ^ m = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hp : p = 0
  · exact ⟨0, Nat.zero_le _, by simp [hp]⟩
  obtain ⟨q, _, hqd, _, κ, hκ, hfact⟩ :=
    fejerRiesz_shifted_factor_up_to_constant p m hp hd hc hpos
  have hval (z : ℂ) (hz : ‖z‖ = 1) : p.eval z / z ^ m = κ * ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    rw [hfact, eval_mul, eval_C, eval_mul, conjugate_reverse_eval_on_unit q z hz, hqd]
    rw [show κ * (q.eval z * (z ^ m * star (q.eval z))) / z ^ m =
        κ * (q.eval z * star (q.eval z)) by field_simp [pow_ne_zero _ hz0]]
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  obtain ⟨z, hz, hnonroot⟩ := exists_unit_nonroot p hp
  have hqz : q.eval z ≠ 0 := by
    intro hq
    have h := hval z hz
    rw [hq, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero, mul_zero] at h
    exact hnonroot ((div_eq_zero_iff.mp h).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))))
  have hN : 0 < ‖q.eval z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hqz) _
  have hK := hpos z hz
  rw [hval z hz] at hK
  have hparts := Complex.nonneg_iff.mp hK
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    zero_add] at hparts
  have hκre : 0 ≤ κ.re := nonneg_of_mul_nonneg_left hparts.1 hN
  have hκim : κ.im = 0 := (mul_eq_zero.mp hparts.2.symm).resolve_right (ne_of_gt hN)
  have hκeq : κ = (κ.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hκim)
  have hκre0 : κ.re ≠ 0 := by
    intro h
    exact hκ (by rw [hκeq, h, Complex.ofReal_zero])
  have hscale : ((Real.sqrt κ.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne hκre (Ne.symm hκre0))))
  refine ⟨C ((Real.sqrt κ.re : ℝ) : ℂ) * q, ?_, ?_⟩
  · rw [natDegree_C_mul hscale, hqd]
  · intro w hw
    rw [hval w hw, eval_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hκre, Complex.ofReal_mul, ← hκeq]

end TuranConvex
