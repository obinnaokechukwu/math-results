module
public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open scoped ComplexOrder Matrix
namespace TuranConvex
private theorem toeplitz_lag_card_nonneg (M k : ℕ) :
    (Finset.univ.filter (fun ij : Fin M × Fin M ↦ toeplitzLag ij = (k : ℤ))).card =
      M - k := by
  classical
  rw [← Finset.card_range (M - k)]
  refine Finset.card_bij (fun ij _ ↦ ij.2.val) ?_ ?_ ?_
  · intro ij hij
    have hd := (Finset.mem_filter.mp hij).2
    have hi := ij.1.isLt
    simp only [toeplitzLag] at hd
    apply Finset.mem_range.mpr
    omega
  · intro ij hij ab hab heq
    have hd := (Finset.mem_filter.mp hij).2
    have he := (Finset.mem_filter.mp hab).2
    simp only [toeplitzLag] at hd he
    apply Prod.ext
    · apply Fin.ext
      omega
    · exact Fin.ext heq
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    let a : Fin M := ⟨j + k, by omega⟩
    let b : Fin M := ⟨j, by omega⟩
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [toeplitzLag, a, b]

/-- The multiplicity of a signed diagonal in a finite square of indices. -/
theorem toeplitz_lag_card (M : ℕ) (k : ℤ) :
    (Finset.univ.filter (fun ij : Fin M × Fin M ↦ toeplitzLag ij = k)).card =
      M - k.natAbs := by
  classical
  cases k with
  | ofNat k => simpa using toeplitz_lag_card_nonneg M k
  | negSucc k =>
      rw [Int.natAbs_negSucc, ← toeplitz_lag_card_nonneg M (k + 1)]
      refine Finset.card_bij (fun ij _ ↦ ij.swap) ?_ ?_ ?_
      · intro ij hij
        have hd := (Finset.mem_filter.mp hij).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [toeplitzLag, Prod.fst_swap, Prod.snd_swap] at hd ⊢
        omega
      · intro ij _ ab _ heq
        simpa using congrArg Prod.swap heq
      · intro ij hij
        have hd := (Finset.mem_filter.mp hij).2
        refine ⟨ij.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simp only [toeplitzLag, Prod.fst_swap, Prod.snd_swap] at hd ⊢
        omega

private theorem toeplitz_mul_phase (θ : ℝ) (i j : ℤ) (z : ℂ) :
    star (toeplitzPhase θ i) * (z * toeplitzPhase θ j) =
      z * toeplitzPhase θ (-(i - j)) := by
  unfold toeplitzPhase
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul]
  have hi : (starRingEnd ℂ) (i : ℂ) = (i : ℂ) := by simp
  rw [hi, Complex.conj_ofReal, Complex.conj_I]
  calc
    _ = z * Complex.exp (((i : ℂ) * (θ : ℂ) * (-Complex.I)) +
      (j : ℂ) * (θ : ℂ) * Complex.I) := by rw [Complex.exp_add]; ring
    _ = _ := by push_cast; congr 2; ring

private theorem toeplitz_summand_eq_weighted (M R : ℕ) (f : ℤ → ℂ)
    (hf : ∀ k : ℤ, R < k.natAbs → f k = 0) :
    (∑ ij : Fin M × Fin M, f (toeplitzLag ij)) =
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ((M - k.natAbs : ℕ) : ℂ) * f k := by
  classical
  let K := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hzero (k : ℤ) (hk : k ∉ K) : f k = 0 := by
    apply hf
    by_contra! hle
    have hle' : (k.natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast hle
    rw [Int.natCast_natAbs, abs_le] at hle'
    exact hk (Finset.mem_Icc.mpr hle')
  calc
    _ = ∑ ij ∈ Finset.univ.filter (fun ij : Fin M × Fin M ↦ toeplitzLag ij ∈ K),
          f (toeplitzLag ij) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ij _
      by_cases h : toeplitzLag ij ∈ K
      · simp [h]
      · simp [h, hzero _ h]
    _ = ∑ k ∈ K, ∑ ij ∈ Finset.univ.filter (fun ij : Fin M × Fin M ↦ toeplitzLag ij = k),
          f (toeplitzLag ij) :=
      (Finset.sum_fiberwise_eq_sum_filter Finset.univ K toeplitzLag (fun ij ↦ f (toeplitzLag ij))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ _ij ∈ Finset.univ.filter (fun ij : Fin M × Fin M ↦ toeplitzLag ij = k), f k := by
          apply Finset.sum_congr rfl
          intro ij h
          rw [(Finset.mem_filter.mp h).2]
        _ = _ := by rw [Finset.sum_const, toeplitz_lag_card, nsmul_eq_mul]

/-- The actual Toeplitz quadratic form is the Fejér-weighted sum of signed lags. -/
theorem toeplitz_quadratic_eq_fejer (M R : ℕ) (c : ℤ → ℂ)
    (hc : ∀ k : ℤ, R < k.natAbs → c k = 0) (θ : ℝ) :
    let v : Fin M → ℂ := fun i ↦ toeplitzPhase θ (i.val : ℤ)
    star v ⬝ᵥ ((signedToeplitz c M) *ᵥ v) =
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ((M - k.natAbs : ℕ) : ℂ) * (c k * toeplitzPhase θ (-k)) := by
  dsimp only
  simp only [signedToeplitz, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.mul_sum, Pi.star_apply]
  calc
    _ = ∑ i : Fin M, ∑ j : Fin M, c (toeplitzLag (i, j)) * toeplitzPhase θ (-toeplitzLag (i, j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact toeplitz_mul_phase θ (i.val : ℤ) (j.val : ℤ) (c (toeplitzLag (i, j)))
    _ = ∑ ij : Fin M × Fin M, c (toeplitzLag ij) * toeplitzPhase θ (-toeplitzLag ij) :=
      (Fintype.sum_prod_type (fun ij : Fin M × Fin M ↦
        c (toeplitzLag ij) * toeplitzPhase θ (-toeplitzLag ij))).symm
    _ = _ :=
      toeplitz_summand_eq_weighted M R (fun k ↦ c k * toeplitzPhase θ (-k))
        (fun k hk ↦ by rw [hc k hk, zero_mul])

/-- Positive finite Toeplitz blocks force the fixed-support polynomial to be nonnegative. -/
theorem toeplitz_polynomial_nonneg (R : ℕ) (c : ℤ → ℂ)
    (hc : ∀ k : ℤ, R < k.natAbs → c k = 0)
    (hpos : ∀ M : ℕ, 0 < M → (signedToeplitz c M).PosSemidef) (θ : ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), c k * toeplitzPhase θ (-k) := by
  let K := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let F := fun k : ℤ ↦ c k * toeplitzPhase θ (-k)
  let P := ∑ k ∈ K, F k
  let E := ∑ k ∈ K, (k.natAbs : ℂ) * F k
  have hquad (M : ℕ) (hM : 0 < M) (hRM : R ≤ M) : 0 ≤ (M : ℂ) * P - E := by
    let v : Fin M → ℂ := fun i ↦ toeplitzPhase θ (i.val : ℤ)
    have hg := (Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mp (hpos M hM)) v
    have hQ := toeplitz_quadratic_eq_fejer M R c hc θ
    change star v ⬝ᵥ ((signedToeplitz c M) *ᵥ v) =
      ∑ k ∈ K, ((M - k.natAbs : ℕ) : ℂ) * F k at hQ
    rw [hQ] at hg
    convert hg using 1
    simp only [P, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k.natAbs ≤ R := by
      have habs : |k| ≤ (R : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      rw [← Int.natCast_natAbs] at habs
      exact_mod_cast habs
    rw [Nat.cast_sub (hkle.trans hRM), sub_mul]
  have hreal (M : ℕ) (hM : 0 < M) (hRM : R ≤ M) :
      0 ≤ (M : ℝ) * P.re - E.re := by
    simpa [Complex.sub_re, Complex.mul_re] using (Complex.nonneg_iff.mp (hquad M hM hRM)).1
  have himag (M : ℕ) (hM : 0 < M) (hRM : R ≤ M) :
      0 = (M : ℝ) * P.im - E.im := by
    simpa [Complex.sub_im, Complex.mul_im] using (Complex.nonneg_iff.mp (hquad M hM hRM)).2
  change 0 ≤ P
  rw [Complex.nonneg_iff]
  constructor
  · by_contra! hp
    have hP : 0 < -P.re := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((-E.re) / (-P.re))
    let M := max N (R + 1)
    have hNM : N ≤ M := le_max_left _ _
    have hRM : R + 1 ≤ M := le_max_right _ _
    have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    have hbound : (-E.re) / (-P.re) < (M : ℝ) := lt_of_lt_of_le hN hNM'
    have hstrict := (div_lt_iff₀ hP).mp hbound
    linarith [hreal M (by omega) (by omega)]
  · have h1 := himag (R + 1) (by omega) (by omega)
    have h2 := himag (R + 2) (by omega) (by omega)
    push_cast at h1 h2
    linarith

end TuranConvex
