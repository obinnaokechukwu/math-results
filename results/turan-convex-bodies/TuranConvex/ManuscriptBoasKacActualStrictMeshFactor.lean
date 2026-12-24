module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Int.Interval
import TuranConvex.ManuscriptBoasKacStrictRegularizedSamples
import TuranConvex.ManuscriptBoasKacActualProfileHermitian
import TuranConvex.ManuscriptBoasKacTrimHermitian
import TuranConvex.ManuscriptBoasKacActualSampledToeplitz
import TuranConvex.ManuscriptBoasKacFejerShiftedLaurentPolynomial
import TuranConvex.ManuscriptBoasKacFejerShiftExactReciprocity
import TuranConvex.ManuscriptBoasKacHermitianLaurentReal
import TuranConvex.ManuscriptBoasKacActualStrictFejer
import TuranConvex.ManuscriptBoasKacFejerCentralCoefficient

open Polynomial
open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_actual_positive_definite_compact_mesh_factor
    (φ : ℝ → ℂ) (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (hHerm : ∀ s : ℝ, φ (-s) = conj (φ s))
    (hPD : ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re)
    (m : ℕ) (hm : 0 < m) :
    ∃ p : ℂ[X], p.natDegree < m ∧
      (∑ j ∈ Finset.range m, ‖p.coeff j‖^2) = (φ 0).re + 2/(m : ℝ) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        (Complex.normSq (p.eval z) : ℂ) =
          (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ ((2/(m : ℝ)) * (k : ℝ)) * z^k) +
            ((2/(m : ℝ) : ℝ) : ℂ) := by
  let δ : ℝ := 2/(m : ℝ)
  let a := manuscript_boaskac_regularized_sample φ m
  let T (r : ℕ) (z : ℂ) := ∑ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), a k * z^k
  have hδ : 0 < δ := div_pos zero_lt_two (Nat.cast_pos.mpr hm)
  obtain ⟨hSmall,hS,hCenter⟩ :=
    manuscript_boaskac_regularized_samples_true_window_and_symmetry φ hZ hHerm m hm
  have hCenterA : a 0 = φ 0 + ((2/(m : ℝ) : ℝ) : ℂ) := hCenter
  have hBase0 : 0 ≤ (φ 0).re := by
    simpa only [Fin.sum_univ_one, map_one, one_mul, sub_self]
      using hPD 1 (fun _ => 0) (fun _ => (1 : ℂ))
  have hA0 : a 0 ≠ 0 := by
    intro h
    have H : 0 < (a 0).re := by
      rw [hCenterA,Complex.add_re,Complex.ofReal_re]
      exact add_pos_of_nonneg_of_pos hBase0 hδ
    exact (ne_of_gt H) (congrArg Complex.re h)
  have hBase (k : ℤ) (hk : k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ)) :
      φ (δ * (k : ℝ)) = 0 := manuscript_original_compact_line_mesh_sample_window φ hZ m hm k hk
  have hBig (z : ℂ) (hz : ‖z‖ = 1) : 0 < (T m z).re := by
    have H := manuscript_actual_sampled_toeplitz_laurent_nonnegative_on_unit_circle φ δ m
      hBase hPD z hz
    rw [show T m z = _ from manuscript_boaskac_laurent_center_perturbation φ m m z,
      Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    exact add_pos_of_nonneg_of_pos H hδ
  obtain ⟨n,hn,hLeft,hRight,hTrim⟩ :=
    (manuscript_fejer_trim_to_true_hermitian_outer_degree (m-1) a hSmall hS).resolve_left
      (fun h => hA0 (h 0))
  have hnm : n < m := by omega
  have hSame (z : ℂ) : T n z = T m z := by
    apply Finset.sum_subset
    · intro k hk
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro k _ hk
      rw [hTrim k hk,zero_mul]
  let Q := manuscript_fejer_shifted_laurent_polynomial n a
  obtain ⟨hQ₀,hC₀,hD,hSelf,hCentral⟩ :=
    manuscript_fejer_shifted_laurent_exact_degree_and_reciprocity n a hS hLeft hRight
  have hEval (z : ℂ) (hz : ‖z‖ = 1) : Q.eval z * (z⁻¹)^n = T n z := by
    have hne : z ≠ 0 := fun h => by rw [h,norm_zero] at hz; exact zero_ne_one hz
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      manuscript_fejer_shifted_laurent_polynomial_circle_value n a z hne
  have hReal (z : ℂ) (hz : ‖z‖ = 1) : (Q.eval z * (z⁻¹)^n).im = 0 :=
    (congrArg Complex.im (hEval z hz)).trans
      (manuscript_boaskac_hermitian_laurent_real_on_unit_circle n a hS z hz)
  have hPos (z : ℂ) (hz : ‖z‖ = 1) : 0 < (Q.eval z * (z⁻¹)^n).re := by
    rw [hEval z hz,hSame z]
    exact hBig z hz
  obtain ⟨p,hp,_,hNorm,hCircle⟩ := manuscript_actual_fejer_positive_hermitian_polynomial_factor
    n Q hQ₀ hC₀ hD hSelf hReal hPos
  refine ⟨p,lt_of_le_of_lt hp hnm,?_,?_⟩
  · calc
      _ = ∑ j ∈ Finset.range (n+1), ‖p.coeff j‖^2 :=
        Turan.boas_fejer_actual_padded_coefficient_norm p n m hnm hp
      _ = (Q.coeff n).re := hNorm
      _ = _ := by rw [hCentral,hCenterA,Complex.add_re,Complex.ofReal_re]
  · intro z hz
    exact (hCircle z hz).symm.trans ((hEval z hz).trans
      ((hSame z).trans (manuscript_boaskac_laurent_center_perturbation φ m m z)))

end TuranConvex
