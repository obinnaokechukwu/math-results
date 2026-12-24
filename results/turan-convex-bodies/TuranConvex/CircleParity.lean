module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
open scoped ComplexOrder

namespace TuranConvex

open Filter Polynomial
open scoped Topology

private theorem cayley_den_nonzero (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  simp [Complex.sub_re, Complex.mul_re] at hRe

/-- The real Cayley path stays on the unit circle. -/
theorem cayleyCirclePath_norm (ζ : ℂ) (hζ : ‖ζ‖ = 1) (t : ℝ) :
    ‖cayleyCirclePath ζ t‖ = 1 := by
  have hconj : (starRingEnd ℂ) (1 - (t : ℂ) * Complex.I) = 1 + (t : ℂ) * Complex.I := by
    simp [Complex.conj_ofReal, Complex.conj_I]
  have hnorm : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ = ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ := by
    rw [← hconj, Complex.norm_conj]
  rw [cayleyCirclePath, norm_mul, norm_div, hζ, hnorm, div_self, one_mul]
  exact norm_ne_zero_iff.mpr (cayley_den_nonzero t)

/-- A nonnegative-real function with a continuous nonzero residual has even order. -/
theorem even_of_nonnegative_real_power_mul (n : ℕ) (H : ℝ → ℂ)
    (hcont : ContinuousAt H 0) (hne : H 0 ≠ 0)
    (hpos : ∀ t : ℝ, 0 ≤ (t : ℂ) ^ n * H t) :
    Even n := by
  by_contra hnot
  have hodd := Nat.not_even_iff_odd.mp hnot
  have hparts (t : ℝ) : 0 ≤ t ^ n * (H t).re ∧ 0 = t ^ n * (H t).im := by
    simpa [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im] using
      Complex.nonneg_iff.mp (hpos t)
  have hre : Tendsto (fun t : ℝ ↦ (H t).re) (𝓝 (0 : ℝ)) (𝓝 (H 0).re) :=
    Complex.continuous_re.continuousAt.comp hcont
  have him : Tendsto (fun t : ℝ ↦ (H t).im) (𝓝 (0 : ℝ)) (𝓝 (H 0).im) :=
    Complex.continuous_im.continuousAt.comp hcont
  have hright : Tendsto (fun t : ℝ ↦ (H t).re) (𝓝[Set.Ioi 0] 0) (𝓝 (H 0).re) :=
    hre.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (fun t : ℝ ↦ (H t).re) (𝓝[Set.Iio 0] 0) (𝓝 (H 0).re) :=
    hre.mono_left nhdsWithin_le_nhds
  have hge : 0 ≤ (H 0).re := by
    apply ge_of_tendsto hright
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact nonneg_of_mul_nonneg_right (hparts t).1 (pow_pos ht n)
  have hle : (H 0).re ≤ 0 := by
    apply le_of_tendsto hleft
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (0 : ℝ))] with t ht
    by_contra! hbad
    exact not_lt_of_ge (hparts t).1 (mul_neg_of_neg_of_pos (hodd.pow_neg ht) hbad)
  have hrightIm : Tendsto (fun t : ℝ ↦ (H t).im) (𝓝[Set.Ioi 0] 0) (𝓝 (H 0).im) :=
    him.mono_left nhdsWithin_le_nhds
  have hzeroEvent : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, (H t).im = 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    exact (mul_eq_zero.mp (hparts t).2.symm).resolve_left (pow_ne_zero _ (ne_of_gt ht))
  have himZero : (H 0).im = 0 :=
    le_antisymm (le_of_tendsto hrightIm (hzeroEvent.mono fun _ h ↦ h.le))
      (ge_of_tendsto hrightIm (hzeroEvent.mono fun _ h ↦ h.ge))
  apply hne
  exact Complex.ext (le_antisymm hle hge) himZero

private theorem cayleyCirclePath_sub (ζ : ℂ) (t : ℝ) :
    cayleyCirclePath ζ t - ζ =
      (t : ℂ) * (2 * Complex.I * ζ / (1 - (t : ℂ) * Complex.I)) := by
  unfold cayleyCirclePath
  field_simp [cayley_den_nonzero t]
  ring

/-- The actual multiplicity at a unit-circle root of a shifted nonnegative Laurent polynomial is even. -/
theorem circle_rootMultiplicity_even (p : Polynomial ℂ) (hp : p ≠ 0) (m : ℕ)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ p.eval z / z ^ m)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    Even (p.rootMultiplicity ζ) := by
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp ζ
  let s := p.rootMultiplicity ζ
  let z := cayleyCirclePath ζ
  let G : ℝ → ℂ := fun t ↦ 2 * Complex.I * ζ / (1 - (t : ℂ) * Complex.I)
  let H : ℝ → ℂ := fun t ↦ (G t) ^ s * q.eval (z t) / (z t) ^ m
  have hzn (t : ℝ) : z t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [cayleyCirclePath_norm ζ hζ]
    exact one_ne_zero
  have hzc : Continuous z :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) cayley_den_nonzero)
  have hGc : Continuous G :=
    Continuous.div continuous_const (by fun_prop) cayley_den_nonzero
  have hHc : Continuous H := (hGc.pow s |>.mul (q.continuous.comp hzc)).div (hzc.pow m)
    (fun t ↦ pow_ne_zero _ (hzn t))
  have hz0 : z 0 = ζ := by simp [z, cayleyCirclePath]
  have hζne : ζ ≠ 0 := by rw [← hz0]; exact hzn _
  have hq : q.eval ζ ≠ 0 := by
    intro h
    exact hndvd (dvd_iff_isRoot.mpr h)
  have hG0 : G 0 ≠ 0 := by
    simp [G, hζne]
  have hH0 : H 0 ≠ 0 := by
    unfold H
    rw [hz0]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hG0) hq) (pow_ne_zero _ hζne)
  refine even_of_nonnegative_real_power_mul s H hHc.continuousAt hH0 ?_
  intro t
  have heval : p.eval (z t) = (((z t) - ζ) ^ s) * q.eval (z t) := by
    simpa [s] using congrArg (fun a : Polynomial ℂ ↦ a.eval (z t)) hpq
  have hdelta : z t - ζ = (t : ℂ) * G t := cayleyCirclePath_sub ζ t
  have hval := hpos (z t) (cayleyCirclePath_norm ζ hζ t)
  rw [heval, hdelta, mul_pow, mul_assoc, mul_div_assoc] at hval
  exact hval

end TuranConvex
