module
public import TuranConvex.ManuscriptActualCommonEvenMomentFamily
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory Metric
open scoped BigOperators ContDiff

namespace TuranConvex

@[expose] public def manuscript_zero_even_multiindex (d N : ℕ) :
    ManuscriptEvenMultiIndex d N :=
  ⟨fun _ => 0, by simp⟩

public theorem manuscript_zero_even_coordinate_monomial (d N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    manuscript_even_coordinate_monomial (manuscript_zero_even_multiindex d N) x = 1 := by
  simp [manuscript_even_coordinate_monomial,manuscript_zero_even_multiindex]

public theorem manuscript_actual_common_even_zero_mass_moment_family (d N : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let I := ManuscriptEvenMultiIndex d N
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : I → ℝ, t (manuscript_zero_even_multiindex d N) = 0 →
      ∃ V : E → ℝ, ContDiff ℝ ∞ V ∧ Function.Even V ∧ HasCompactSupport V ∧
        tsupport V ⊆ ball 0 (1/2) ∧ Integrable V ∧
        MemLp (fun x => (V x : ℂ)) 2 volume ∧ (∫ x, V x) = 0 ∧
        (∀ i : I, (∫ x, V x * manuscript_even_coordinate_monomial i x) = t i) ∧
        Real.sqrt (∫ x, (V x)^2) ≤ C * ‖t‖ := by
  intro E I
  obtain ⟨C,hC,hV⟩ := manuscript_actual_common_even_moment_family d N
  refine ⟨Real.sqrt C,Real.sqrt_nonneg C,?_⟩
  intro t ht
  obtain ⟨V,hVA,hVE,hVC,hVS,hVI,hVM,hVB⟩ := hV t
  have hV2 : MemLp V 2 volume := hVA.continuous.memLp_of_hasCompactSupport hVC
  have h0 := hVM (manuscript_zero_even_multiindex d N)
  simp only [manuscript_zero_even_coordinate_monomial,mul_one,ht] at h0
  refine ⟨V,hVA,hVE,hVC,hVS,hVI,hV2.ofReal,h0,hVM,?_⟩
  exact (Real.sqrt_le_sqrt hVB).trans_eq (by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg t)])

end TuranConvex
