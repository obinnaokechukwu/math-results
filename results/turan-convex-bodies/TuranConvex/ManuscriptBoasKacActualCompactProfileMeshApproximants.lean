module
public import Mathlib.Analysis.Complex.Exponential
public import TuranConvex.ManuscriptBoasKacRestrictedFourierCoordinate
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptBoasKacActualStrictMeshFactor
import TuranConvex.ManuscriptBoasKacMeshWindowFactorContinuous
import TuranConvex.ManuscriptBoasKacActualLaurentRiemannLimit
import TuranConvex.ManuscriptBoasKacPerturbedMeshEnergyLimit
import TuranConvex.ManuscriptBoasKacRestrictedSupportedMeshConversion

open Set Filter MeasureTheory Polynomial
open scoped Topology BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_actual_mesh_fourier_approximants_restricted
    (φ : ℝ → ℂ) (W : ℝ → ℝ) (hφC : Continuous φ)
    (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (hHerm : ∀ s : ℝ, φ (-s) = conj (φ s))
    (hPD : ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re)
    (hLine : ∀ t : ℝ,
      (W t : ℂ) = ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) :
    ∃ u : ℕ → Lp ℂ 2 manuscript_boaskac_line_measure, ∃ R : ℝ,
      (∀ n, ‖u n‖ ≤ R) ∧
      ∀ t : ℝ, Tendsto (fun n => ‖∫ s : ℝ, u n s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
        ∂manuscript_boaskac_line_measure‖^2) atTop (𝓝 (W t)) := by
  classical
  let δ (n : ℕ) : ℝ := 2/((n+1 : ℕ) : ℝ)
  have hp (n : ℕ) := manuscript_boaskac_actual_positive_definite_compact_mesh_factor
    φ hZ hHerm hPD (n+1) (Nat.succ_pos n)
  choose p hpdeg hpEnergy hpCircle using hp
  let f (n : ℕ) := manuscript_boaskac_step_density (n+1) (p n).coeff
  have hf (n : ℕ) := manuscript_boaskac_step_density_exact_domain_and_energy
    (n+1) (Nat.succ_pos n) (p n).coeff
  have hu (n : ℕ) := manuscript_boaskac_supported_Lp2_restrict_norm_and_transform
    (f n) (hf n).1 (hf n).2.2.1
  choose u huBound huFourier using hu
  have hδBound (n : ℕ) : δ n ≤ 2 := by
    exact div_le_self zero_le_two (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hφ₀ : 0 ≤ (φ 0).re := by
    simpa only [Fin.sum_univ_one, map_one, one_mul, sub_self]
      using hPD 1 (fun _ => 0) (fun _ => (1 : ℂ))
  refine ⟨u,Real.sqrt ((φ 0).re+2),?_,?_⟩
  · intro n
    apply (Real.le_sqrt (norm_nonneg _) (add_nonneg hφ₀ zero_le_two)).2
    calc
      _ ≤ ∫ s : ℝ, ‖f n s‖^2 := huBound n
      _ = ∑ j ∈ Finset.range (n+1), ‖(p n).coeff j‖^2 := (hf n).2.2.2
      _ = (φ 0).re + δ n := hpEnergy n
      _ ≤ _ := add_le_add_right (hδBound n) _
  · intro t
    let z (n : ℕ) := Complex.exp ((-(δ n*t) : ℝ)*Complex.I)
    let T (n : ℕ) :=
      ∑ k ∈ Finset.Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ), φ (δ n*(k : ℝ)) * (z n)^k
    have hz (n : ℕ) : ‖z n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hδ : Tendsto δ atTop (𝓝 (0 : ℝ)) := by
      have H : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
      have V : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [δ,Nat.cast_succ,mul_one_div,mul_zero] using H.mul V
    have hC := manuscript_boaskac_cell_window_factor_continuous_normalized
    have hJ : Tendsto (fun n => manuscript_boaskac_cell_window_factor (δ n*t)) atTop (𝓝 1) := by
      have B : Tendsto (fun n => δ n*t) atTop (𝓝 (0 : ℝ)) := by
        simpa only [zero_mul] using hδ.mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t))
      rw [← hC.2]
      exact (hC.1.continuousAt (x := (0 : ℝ))).tendsto.comp B
    have hS : Tendsto (fun n => (δ n : ℂ) * T n) atTop (𝓝 (W t : ℂ)) := by
      rw [hLine t]
      exact manuscript_boaskac_actual_original_laurent_riemann_limit φ hφC hZ t
    refine manuscript_boaskac_actual_delta_squared_perturbation_leaves_energy_limit
      δ hδ (fun n => manuscript_boaskac_cell_window_factor (δ n*t)) (fun n => (δ n : ℂ)*T n)
      hJ (W t) hS _ ?_
    intro n
    have hR := congrArg Complex.re (hpCircle n (z n) (hz n))
    rw [Complex.ofReal_re,Complex.add_re,Complex.ofReal_re] at hR
    rw [huFourier n t]
    have hA := manuscript_boaskac_actual_mesh_step_transform_squared
      (n+1) (Nat.succ_pos n) (p n) (hpdeg n) t
    change ‖∫ s : ℝ, f n s * Complex.exp ((-(s*t) : ℝ)*Complex.I)‖^2 =
      ‖manuscript_boaskac_cell_window_factor (δ n*t)‖^2 * (((δ n : ℂ)*T n).re + (δ n)^2)
    have hA' : ‖∫ s : ℝ, f n s * Complex.exp ((-(s*t) : ℝ)*Complex.I)‖^2 =
        δ n * ‖manuscript_boaskac_cell_window_factor (δ n*t)‖^2 *
          Complex.normSq ((p n).eval (z n)) := hA
    change Complex.normSq ((p n).eval (z n)) = (T n).re + δ n at hR
    rw [hA', hR, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

end TuranConvex
