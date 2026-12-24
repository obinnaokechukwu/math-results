module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set MeasureTheory
open scoped Topology
namespace TuranConvex

/-- Measured cap telescope via the actual bounded continuous cutoff rows.
The original restricted Lebesgue measure and physical support condition are
unchanged; the scalar rows are discharged by the actual dyadic cutoff. -/
public theorem manuscript_physical_cap_measured_telescope_from_cutoff_rows
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (hf : IntegrableOn f (Ioo (0:ℝ) 1))
    (hCut : ∀ r : ℝ, r∈Ioo (0:ℝ) 1 → (2/3:ℝ)<r → f r=0)
    (z : ℕ → ℝ → ℝ)
    (hZ : ∀ j, Continuous (z j))
    (hB : ∀ j r, 0<r → ‖z j r‖≤(1:ℝ)) :
    let T := fun N (r : ℝ) => ∑ j ∈ Finset.range N, z j r
    (∀ N r, 0<r → 0≤T N r ∧ T N r≤1) →
    (∀ r, 0<r → r≤(2/3:ℝ) → Tendsto (fun N => T N r) atTop (𝓝 (1:ℝ))) →
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      ∫ r in Ioo (0:ℝ) 1, z j r • f r)
      atTop (𝓝 (∫ r in Ioo (0:ℝ) 1, f r)) := by
  intro T hT hSmall
  let J := Ioo (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict J
  have hμ : ∀ᵐ r ∂μ, r∈J := ae_restrict_mem measurableSet_Ioo
  have hI (j : ℕ) : Integrable (fun r : ℝ => z j r • f r) μ :=
    hf.bdd_smul 1 (hZ j).aestronglyMeasurable
      (hμ.mono (fun r hr => hB j r hr.1))
  have hMeas (N : ℕ) : AEStronglyMeasurable (fun r : ℝ => T N r • f r) μ :=
    (continuous_finsetSum _ (fun j _ => hZ j)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hBound (N : ℕ) : ∀ᵐ r ∂μ, ‖T N r • f r‖≤‖f r‖ := by
    filter_upwards [hμ] with r hr
    obtain ⟨h₀,h₁⟩ := hT N r hr.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (one_mul _)
  have hLim : ∀ᵐ r ∂μ, Tendsto (fun N => T N r • f r) atTop (𝓝 (f r)) := by
    filter_upwards [hμ] with r hr
    by_cases hsmall : r≤(2/3:ℝ)
    · have hConst : Tendsto (fun _ : ℕ => f r) atTop (𝓝 (f r)) := tendsto_const_nhds
      have hh := (hSmall r hr.1 hsmall).smul hConst
      simpa only [one_smul] using hh
    · simp only [hCut r hr (lt_of_not_ge hsmall),smul_zero]
      exact tendsto_const_nhds
  have hDC := tendsto_integral_of_dominated_convergence (fun r => ‖f r‖) hMeas
    hf.norm hBound hLim
  have hSum (N : ℕ) : (∫ r, T N r • f r ∂μ)=
      ∑ j ∈ Finset.range N, ∫ r, z j r • f r ∂μ := by
    change (∫ r, (∑ j ∈ Finset.range N, z j r) • f r ∂μ)=_
    simp only [Finset.sum_smul]
    exact integral_finsetSum _ (fun j _ => hI j)
  simpa only [hSum] using hDC

end TuranConvex
