module

public import TuranConvex.ManuscriptPhysicalCapIntegralTelescope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptPhysicalCapAnnularSumDecay
import Mathlib.Tactic.NormNum

open Filter Set MeasureTheory
open scoped BigOperators Topology
namespace TuranConvex

/-- Measured limit of the true derivative's annular decomposition.
For each physical annulus the exact integrated row is a finite
frequency polynomial with common unit pole factor, not an assumed
bound on the whole profile. Summing and passing to the literal cap
integral gives the uniform pre-boundary decay scale. -/
public theorem manuscript_physical_cap_derivative_from_annular_rows
    (n j : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0)
    (f : ℝ → ℂ) (hf : IntegrableOn f (Ioo (0:ℝ) 1))
    (hCut : ∀ r : ℝ, r∈Ioo (0:ℝ) 1 → (2/3:ℝ)<r → f r=0)
    (u : ℂ) (hu : ‖u‖=1) (C : ℕ → ℝ) (hC : ∀ p, 0≤C p)
    (J : ℕ → ℕ → ℂ) :
    let R := fun l : ℕ => (2/3:ℝ)*(1/2:ℝ)^l
    let r := fun l : ℕ => |t| * (R l)^2
    let z := fun l : ℕ => Complex.I*Complex.ofReal (-t*(R l)^2)
    let A := fun l : ℕ => ∫ v in Ioo (0:ℝ) 1,
      manuscriptCapDyadicAnnularCutoff (v/R l) • f v
    (∀ p l : ℕ, ‖J p l‖≤C p*min 1 ((r l)⁻¹)^(p+n+1)) →
    (∀ l : ℕ, A l=Complex.ofReal ((R l)^n)*u*
      (∑ p ∈ Finset.range (j+1), (z l)^p*J p l)) →
    (Real.sqrt |t|)^n * ‖∫ v in Ioo (0:ℝ) 1, f v‖ ≤
      ∑ p ∈ Finset.range (j+1),
        C p*(1/(1-(1/2:ℝ)^(n+2*p))+1/(1-(1/2:ℝ)^(n+2))) := by
  intro R r z A hJ hA
  let s := Real.sqrt |t|
  let P := Finset.range (j+1)
  let b := fun p l => (R l)^n*(r l)^p*‖J p l‖
  let D := fun p : ℕ => C p*(1/(1-(1/2:ℝ)^(n+2*p))+1/(1-(1/2:ℝ)^(n+2)))
  have hR (l : ℕ) : 0≤R l := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hz (l : ℕ) : ‖z l‖=r l := by
    simp only [z,r,norm_mul,Complex.norm_I,Complex.norm_real,one_mul,
      Real.norm_eq_abs,abs_neg,abs_of_nonneg (pow_nonneg (hR l) _)]
  have hNorm (l : ℕ) : ‖A l‖≤∑ p ∈ P, b p l := by
    rw [hA,norm_mul,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hR l) _)]
    calc
      _ ≤ (R l)^n*(∑ p ∈ P, ‖(z l)^p*J p l‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (hR l) _)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [norm_mul,norm_pow,hz]
        exact (mul_assoc _ _ _).symm
  have hPartial (N : ℕ) : s^n*‖∑ l ∈ Finset.range N, A l‖≤∑ p ∈ P, D p := by
    calc
      _ ≤ s^n*(∑ l ∈ Finset.range N, ‖A l‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (Real.sqrt_nonneg _) _)
      _ ≤ s^n*(∑ l ∈ Finset.range N, ∑ p ∈ P, b p l) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => hNorm l))
          (pow_nonneg (Real.sqrt_nonneg _) _)
      _ = ∑ p ∈ P, s^n*(∑ l ∈ Finset.range N, b p l) := by
        rw [Finset.sum_comm,Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun p _ =>
        manuscript_physical_cap_annular_sum_decay n p hn t ht (C p) (hC p)
          (J p) (hJ p) N)
  have hLim := manuscript_physical_cap_integral_telescope f hf hCut
  have hNormLim : Tendsto (fun N : ℕ => s^n*‖∑ l ∈ Finset.range N, A l‖) atTop
      (𝓝 (s^n*‖∫ v in Ioo (0:ℝ) 1, f v‖)) := tendsto_const_nhds.mul hLim.norm
  exact le_of_tendsto hNormLim (Filter.Eventually.of_forall hPartial)

end TuranConvex
