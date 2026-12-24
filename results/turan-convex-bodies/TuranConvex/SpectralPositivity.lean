module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Ring
public section
open MeasureTheory
open scoped ComplexOrder FourierTransform RealInnerProductSpace
namespace TuranConvex

open Matrix
private noncomputable def invCharacter {d : ℕ} (x ξ : Ambient d) : ℂ :=
  Complex.exp (((2*Real.pi*inner ℝ ξ x : ℝ) : ℂ)*Complex.I)

private theorem invCharacter_sub {d : ℕ} (x y ξ : Ambient d) :
    invCharacter (x-y) ξ = invCharacter x ξ * star (invCharacter y ξ) := by
  unfold invCharacter
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem invCharacter_int {d : ℕ} {g : Ambient d → ℂ}
    (hg : Integrable g) (x : Ambient d) :
    Integrable (fun ξ ↦ invCharacter x ξ * g ξ) := by
  apply hg.bdd_mul (c:=1)
  · apply Continuous.aestronglyMeasurable
    unfold invCharacter
    fun_prop
  · apply Filter.Eventually.of_forall
    intro ξ
    exact (Complex.norm_exp_ofReal_mul_I _).le

/-- Integrable a.e.-nonnegative spectral density yields the true physical Gram cone. -/
theorem positiveDefinite_fourierInv {d : ℕ} {g : Ambient d → ℂ}
    (hg : Integrable g) (hpos : ∀ᵐ ξ, (0 : ℂ) ≤ g ξ) : PositiveDefinite (𝓕⁻ g) := by
  classical
  intro n x
  apply Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro c
  let b (i j : Fin n) (ξ : Ambient d) := star (c i) * ((invCharacter (x i - x j) ξ * g ξ) * c j)
  have hb (i j : Fin n) : Integrable (b i j) := ((invCharacter_int hg _).mul_const (c j)).const_mul _
  have hj (i j : Fin n) : ∫ ξ, b i j ξ = star (c i) * ((𝓕⁻ g) (x i-x j) * c j) := by
    unfold b
    rw [integral_const_mul, integral_mul_const, Real.fourierInv_eq']
    rfl
  have he : star c ⬝ᵥ (Matrix.of (fun i j ↦ (𝓕⁻ g) (x i-x j)) *ᵥ c) =
      ∫ ξ, ∑ i, ∑ j, b i j ξ := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hb i j))]
    simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hb _ j), hj]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [hpos] with ξ hξ
  let z := ∑ j, c j * star (invCharacter (x j) ξ)
  have hsum : ∑ i, ∑ j, b i j ξ = g ξ * (star z * z) := by
    simp only [z, star_sum]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b, invCharacter_sub, star_mul, star_star]
    ring
  rw [hsum]
  exact mul_nonneg hξ (star_mul_self_nonneg _)

/-- Fourier positivity implies physical positivity under the two inversion integrability hypotheses. -/
theorem positiveDefinite_of_fourier_nonneg {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hh : Integrable (𝓕 f))
    (hpos : ∀ᵐ ξ, (0 : ℂ) ≤ (𝓕 f) ξ) : PositiveDefinite f := by
  simpa only [hc.fourierInv_fourier_eq hf hh] using positiveDefinite_fourierInv hh hpos

/-- Angular phase at 2π times the frequency equals Mathlib's forward Fourier convention. -/
theorem angularFourier_two_pi {d : ℕ} (f : Ambient d → ℂ) (w : Ambient d) :
    angularFourier f ((2*Real.pi) • w) = (𝓕 f) w := by
  rw [angularFourier, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_smul_right, smul_eq_mul]
  push_cast
  congr 2
  ring

/-- The manuscript's everywhere angular positivity is sufficient, with explicit dual integrability. -/
theorem positiveDefinite_of_angularFourier_nonneg {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hh : Integrable (𝓕 f))
    (hpos : ∀ ξ, (0 : ℂ) ≤ angularFourier f ξ) : PositiveDefinite f := by
  apply positiveDefinite_of_fourier_nonneg hc hf hh
  exact Filter.Eventually.of_forall fun ξ ↦ by simpa only [angularFourier_two_pi] using hpos ((2*Real.pi) • ξ)
end TuranConvex
