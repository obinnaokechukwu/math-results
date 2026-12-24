module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set

namespace TuranConvex

@[expose] public noncomputable def manuscript_residual_spectral_plateau (s : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * max (min (s+3) 1 - max (s-3) (-1)) 0

public theorem manuscript_residual_spectral_plateau_exact_overlap
    (s : ℝ) :
    manuscript_residual_spectral_plateau s =
      (2 : ℝ)⁻¹ * (∫ y in Icc (-1 : ℝ) 1, (Icc (-3 : ℝ) 3).indicator (fun _ => (1 : ℝ)) (s-y)) := by
  have hI : (fun y : ℝ => (Icc (-3 : ℝ) 3).indicator (fun _ => (1 : ℝ)) (s-y)) =
      (Icc (s-3) (s+3)).indicator (fun _ => (1 : ℝ)) := by
    funext y
    have hm : s-y ∈ Icc (-3 : ℝ) 3 ↔ y ∈ Icc (s-3) (s+3) := by
      constructor
      · intro h
        exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
      · intro h
        exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
    by_cases h : y ∈ Icc (s-3) (s+3)
    · rw [indicator_of_mem (hm.2 h), indicator_of_mem h]
    · rw [indicator_of_notMem (fun hx => h (hm.1 hx)), indicator_of_notMem h]
  have hK : Icc (s-3) (s+3) ∩ Icc (-1 : ℝ) 1 =
      Icc (max (s-3) (-1)) (min (s+3) 1) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]
    exact ⟨fun H => ⟨⟨H.1.1,H.2.1⟩,⟨H.1.2,H.2.2⟩⟩,
      fun H => ⟨⟨H.1.1,H.2.1⟩,⟨H.1.2,H.2.2⟩⟩⟩
  rw [hI, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    hK, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
  rfl

public theorem manuscript_residual_spectral_plateau_properties :
    Continuous manuscript_residual_spectral_plateau ∧
      Function.support manuscript_residual_spectral_plateau ⊆ Icc (-4) 4 ∧
      ∀ s ∈ Icc (-2 : ℝ) 2, manuscript_residual_spectral_plateau s = 1 := by
  refine ⟨?_,?_,?_⟩
  · unfold manuscript_residual_spectral_plateau
    fun_prop
  · intro s hs
    by_contra hn
    have h : s < -4 ∨ 4 < s := by
      by_cases hlo : -4 ≤ s
      · right
        exact lt_of_not_ge (fun hhi => hn ⟨hlo,hhi⟩)
      · exact Or.inl (lt_of_not_ge hlo)
    have hw : min (s+3) 1 - max (s-3) (-1) ≤ 0 := by
      rcases h with hl | hr
      · linarith only [hl,min_le_left (s+3) (1 : ℝ),le_max_right (s-3) (-1 : ℝ)]
      · linarith only [hr,min_le_right (s+3) (1 : ℝ),le_max_left (s-3) (-1 : ℝ)]
    exact (Function.mem_support.mp hs) (by
      simp only [manuscript_residual_spectral_plateau,max_eq_right hw,mul_zero])
  · intro s hs
    have hhi : 1 ≤ s+3 := by linarith only [hs.1]
    have hlo : s-3 ≤ -1 := by linarith only [hs.2]
    rw [manuscript_residual_spectral_plateau,min_eq_right hhi,max_eq_right hlo]
    norm_num

end TuranConvex
