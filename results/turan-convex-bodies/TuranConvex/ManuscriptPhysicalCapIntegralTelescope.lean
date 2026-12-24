module

public import TuranConvex.ManuscriptCapDyadicTelescope
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptPhysicalCapDyadicCutoffRows
import TuranConvex.ManuscriptPhysicalCapMeasuredTelescopeFromCutoffRows

open Filter Set MeasureTheory
open scoped Topology
namespace TuranConvex

/-- Genuine measured annular telescope on the original positive
cap radius. Every partial sum is dominated by the actual integrable
physical row, with no comparison to a formally inserted series. -/
public theorem manuscript_physical_cap_integral_telescope
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (hf : IntegrableOn f (Ioo (0:ℝ) 1))
    (hCut : ∀ r : ℝ, r∈Ioo (0:ℝ) 1 → (2/3:ℝ)<r → f r=0) :
    let R := fun j : ℕ => (2/3:ℝ)*(1/2:ℝ)^j
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
      ∫ r in Ioo (0:ℝ) 1, manuscriptCapDyadicAnnularCutoff (r/R j) • f r)
      atTop (𝓝 (∫ r in Ioo (0:ℝ) 1, f r)) := by
  intro R
  let z := fun j (r : ℝ) => manuscriptCapDyadicAnnularCutoff (r/R j)
  obtain ⟨hZ,hB,hBound,hLim⟩ := manuscript_physical_cap_dyadic_cutoff_rows
  exact manuscript_physical_cap_measured_telescope_from_cutoff_rows f hf hCut z
    hZ hB hBound hLim

end TuranConvex
