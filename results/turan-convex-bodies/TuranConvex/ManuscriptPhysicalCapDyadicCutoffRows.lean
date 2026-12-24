module

public import TuranConvex.ManuscriptCapDyadicTelescope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology
namespace TuranConvex

/-- Actual scalar cutoff rows for the physical positive cap telescope.
The original dyadic scale and transition function are unchanged. -/
public theorem manuscript_physical_cap_dyadic_cutoff_rows :
    let R := fun j : ℕ => (2/3:ℝ)*(1/2:ℝ)^j
    let z := fun j (r : ℝ) => manuscriptCapDyadicAnnularCutoff (r/R j)
    let T := fun N (r : ℝ) => ∑ j ∈ Finset.range N, z j r
    (∀ j, Continuous (z j)) ∧
    (∀ j r, 0<r → ‖z j r‖≤(1:ℝ)) ∧
    (∀ N r, 0<r → 0≤T N r ∧ T N r≤1) ∧
    (∀ r, 0<r → r≤(2/3:ℝ) → Tendsto (fun N => T N r) atTop (𝓝 (1:ℝ))) := by
  intro R z T
  have hData := manuscript_cap_dyadic_cutoff_data
  have hT (r : ℝ) (hr : 0<r) :=
    manuscript_cap_dyadic_telescope r hr
  have hZ (j : ℕ) : Continuous (z j) :=
    ((hData.2.2.2.2.1 0).continuous).comp (continuous_id.div_const (R j))
  have hB (j : ℕ) (r : ℝ) (hr : 0<r) : ‖z j r‖≤(1:ℝ) := by
    let a := z j r
    change |a|≤1
    have hz₀ : 0≤r/R j := div_nonneg hr.le
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
    have hNonneg : 0≤a :=
      sub_nonneg.mpr (hData.2.2.2.1 (by linarith only [hz₀]))
    rw [abs_of_nonneg hNonneg]
    exact (sub_le_self _ (hData.1 _).1).trans (hData.1 _).2
  have hBound (N : ℕ) (r : ℝ) (hr : 0<r) : 0≤T N r ∧ T N r≤1 :=
    (hT r hr).2.1 N
  have hLim (r : ℝ) (hr : 0<r) (hsmall : r≤(2/3:ℝ)) :
      Tendsto (fun N => T N r) atTop (𝓝 (1:ℝ)) := by
    have hR0 : R 0=(2/3:ℝ) := by simp only [R,pow_zero,mul_one]
    have hOne : manuscriptCapDyadicBaseCutoff (r/R 0)=1 := by
      apply hData.2.1
      rw [hR0]
      exact (div_le_iff₀ (by norm_num)).mpr (by simpa only [one_mul] using hsmall)
    have hRaw : Tendsto (fun N => T N r) atTop
        (𝓝 (manuscriptCapDyadicBaseCutoff (r / R 0))) := (hT r hr).2.2
    rw [hOne] at hRaw
    exact hRaw
  exact ⟨hZ,hB,hBound,hLim⟩

end TuranConvex
