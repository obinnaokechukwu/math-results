module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.ManuscriptBoasKacDisjointStepCellEnergy
import TuranConvex.ManuscriptLpTwoFromNormSquare

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def manuscript_boaskac_mesh (m : ℕ) : ℝ := 2 / (m : ℝ)

@[expose] public noncomputable def manuscript_boaskac_mesh_cell (m j : ℕ) : Set ℝ :=
  Ico (-1 + (j : ℝ) * manuscript_boaskac_mesh m)
    (-1 + (j : ℝ) * manuscript_boaskac_mesh m + manuscript_boaskac_mesh m)

@[expose] public noncomputable def manuscript_boaskac_step_density (m : ℕ) (a : ℕ → ℂ)
    (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, (manuscript_boaskac_mesh_cell m j).indicator
    (fun _ => ((Real.sqrt (manuscript_boaskac_mesh m) : ℝ) : ℂ)⁻¹ * a j) s

public theorem manuscript_boaskac_step_density_exact_domain_and_energy
    (m : ℕ) (hm : 0 < m) (a : ℕ → ℂ) :
    Function.support (manuscript_boaskac_step_density m a) ⊆ Icc (-1) 1 ∧
    Integrable (manuscript_boaskac_step_density m a) ∧
    MemLp (manuscript_boaskac_step_density m a) 2 volume ∧
    (∫ s : ℝ, ‖manuscript_boaskac_step_density m a s‖ ^ 2) =
      ∑ j ∈ Finset.range m, ‖a j‖ ^ 2 := by
  let δ := manuscript_boaskac_mesh m
  let S := manuscript_boaskac_mesh_cell m
  let b (j : ℕ) : ℂ := ((Real.sqrt δ : ℝ) : ℂ)⁻¹ * a j
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos zero_lt_two hmR
  have hEnd : (m : ℝ) * δ = 2 := mul_div_cancel₀ 2 hmR.ne'
  have hMeas (j : ℕ) : MeasurableSet (S j) := measurableSet_Ico
  have hLen (j : ℕ) : volume.real (S j) = δ := by
    change volume.real (Ico (-1 + (j : ℝ)*δ) (-1 + (j : ℝ)*δ + δ)) = δ
    rw [Real.volume_real_Ico_of_le (by linarith only [hδ])]
    ring
  have hFin (j : ℕ) : volume (S j) ≠ ⊤ := by
    change volume (Ico (-1 + (j : ℝ)*δ) (-1 + (j : ℝ)*δ + δ)) ≠ ⊤
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hOrdered (i j : ℕ) (hij : i < j) : Disjoint (S i) (S j) := by
    have hCast : (i : ℝ)+1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hEdge : -1 + (i : ℝ)*δ + δ ≤ -1 + (j : ℝ)*δ := by
      nlinarith only [mul_le_mul_of_nonneg_right hCast hδ.le]
    exact Set.disjoint_left.mpr (fun _ hi hj => (not_lt_of_ge (hEdge.trans hj.1)) hi.2)
  have hDis (i : ℕ) (_ : i ∈ Finset.range m) (j : ℕ) (_ : j ∈ Finset.range m) (hij : i ≠ j) :
      Disjoint (S i) (S j) :=
    (lt_or_gt_of_ne hij).elim (hOrdered i j) (fun h => (hOrdered j i h).symm)
  have hSup (j : ℕ) (hj : j ∈ Finset.range m) : S j ⊆ Icc (-1) 1 := by
    intro s hs
    have hCast : (j : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hLeft : -1 ≤ -1 + (j : ℝ)*δ := by
      linarith only [mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)) hδ.le]
    have hRight : -1 + (j : ℝ)*δ + δ ≤ 1 := by
      nlinarith only [mul_le_mul_of_nonneg_right hCast hδ.le,hEnd]
    exact ⟨hLeft.trans hs.1, hs.2.le.trans hRight⟩
  have hf₁ : Integrable (manuscript_boaskac_step_density m a) := by
    exact integrable_finsetSum _ fun j _ =>
      (integrable_indicator_iff (hMeas j)).2 (integrableOn_const (hFin j))
  have hs : Integrable (fun s : ℝ => ‖manuscript_boaskac_step_density m a s‖^2) := by
    have H (j : ℕ) : Integrable ((S j).indicator (fun _ => ‖b j‖^2)) :=
      (integrable_indicator_iff (hMeas j)).2 (integrableOn_const (hFin j))
    apply (integrable_finsetSum (Finset.range m) (fun j _ => H j)).congr
    exact ae_of_all _ fun s => (manuscript_step_cell_norm_square (Finset.range m) S b hDis s).symm
  refine ⟨?_,hf₁,manuscript_memLp_two_of_integrable_norm_sq _ hf₁.aestronglyMeasurable hs,?_⟩
  · intro s hs
    by_contra hOutside
    apply hs
    exact Finset.sum_eq_zero fun j hj =>
      Set.indicator_of_notMem (fun h => hOutside (hSup j hj h)) _
  · calc
      _ = ∑ j ∈ Finset.range m, volume.real (S j) * ‖b j‖^2 :=
        manuscript_step_cell_integral_norm_square (Finset.range m) S b
          (fun j _ => hMeas j) (fun j _ => hFin j) hDis
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have hNorm : ‖b j‖^2 = δ⁻¹ * ‖a j‖^2 := by
          change ‖((Real.sqrt δ : ℝ) : ℂ)⁻¹ * a j‖^2 = _
          rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hδ.le]
        rw [hLen j,hNorm,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]

end TuranConvex
