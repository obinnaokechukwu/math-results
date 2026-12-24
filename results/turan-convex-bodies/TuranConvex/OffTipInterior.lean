module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.SpectralPositivity
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rapid angular decay of compactly supported interior terms -/

public section
open MeasureTheory
open scoped BigOperators FourierTransform Pointwise RealInnerProductSpace Topology
namespace TuranConvex

/-- An actual physical interior cutoff, with no moving graph or synthetic
body. The fixed-t smooth integral uses the same true vertical IBP estimate. -/
theorem offTip_interior_patch_decay {d n : ℕ} (K : SymmetricBody d)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j v : Fin d) (_hjv : j ≠ v)
    (χ : Ambient d → ℝ) (hχ : ContDiff ℝ (n+1 : ℕ) χ)
    (hχc : HasCompactSupport χ) (hχi : tsupport χ ⊆ interior (K.1 : Set (Ambient d)))
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u : Ambient d, ‖u‖ ≤ R →
      ‖angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ))
        (L • b v + u)‖ ≤ C / L^n := by
  classical
  -- Smooth interior decay does not require choosing a free horizontal axis.
  let f : Ambient d → ℂ := fun x ↦ (χ x : ℂ)
  have hf : ContDiff ℝ (n : ℕ∞) f :=
    (Complex.ofRealCLM.contDiff.comp hχ).of_le (by exact_mod_cast Nat.le_succ n)
  have hfc : HasCompactSupport f := hχc.comp_left Complex.ofReal_zero
  have hInt (k m : ℕ) (hk : (k:ℕ∞) ≤ 0) (hm : (m:ℕ∞) ≤ n) :
      Integrable (fun x ↦ ‖x‖^k * ‖iteratedFDeriv ℝ m f x‖) := by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
    subst k
    have hmd := hf.continuous_iteratedFDeriv (m := m) (by exact_mod_cast hm)
    simpa only [pow_zero,one_mul] using
      (hmd.integrable_of_hasCompactSupport (hfc.iteratedFDeriv m)).norm
  let D := (2:ℝ)^n * ∑ p ∈ Finset.range 1 ×ˢ Finset.range (n+1),
    ∫ x : Ambient d, ‖x‖^p.1 * ‖iteratedFDeriv ℝ p.2 f x‖
  have hD : 0 ≤ D := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ by positivity))
  have hDecay (w : Ambient d) : ‖w‖^n * ‖(𝓕 f) w‖ ≤ D := by
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := n)
      (k := 0) (n := n) hf hInt le_rfl le_rfl w
    simpa only [D,norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add] using h
  let I := ∫ x : Ambient d, ‖f x‖
  have hI : 0 ≤ I := integral_nonneg (fun _ ↦ norm_nonneg _)
  let S := max 1 (2*R)
  have hS : 0 ≤ S := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR.le).trans (le_max_right _ _)
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let A := (2*τ)^n * D
  let B := I * S^n
  have hA : 0 ≤ A := mul_nonneg (by positivity) hD
  have hB : 0 ≤ B := mul_nonneg hI (pow_nonneg hS _)
  have hcut : (fun x : Ambient d ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ)) = f := by
    funext x
    by_cases hx : x ∈ (K.1 : Set (Ambient d))
    · simp only [bodyIndicator,Set.indicator_of_mem hx,one_mul,f]
    · have hχ0 : χ x = 0 := not_not.mp (fun hn ↦
        hx (interior_subset (hχi (subset_tsupport χ (Function.mem_support.mpr hn)))))
      simp only [f,hχ0,Complex.ofReal_zero,mul_zero]
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro L hL u hu
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let ξ := L • b v + u
  let w := τ⁻¹ • ξ
  have hξ : τ • w = ξ := by
    dsimp only [w]
    rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
  change ‖angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ)) ξ‖ ≤ _
  rw [hcut,← hξ,show τ = 2 * Real.pi from rfl,angularFourier_two_pi]
  apply (le_div_iff₀ (pow_pos hL₀ n)).2
  by_cases hlarge : 2*R ≤ L
  · have hLnorm : ‖L • b v‖ = L := by
      rw [norm_smul,b.orthonormal.norm_eq_one,Real.norm_eq_abs,abs_of_pos hL₀,mul_one]
    have hgeom : L ≤ ‖ξ‖ + ‖u‖ := by
      rw [← hLnorm,show L • b v = ξ-u by dsimp only [ξ]; abel]
      exact norm_sub_le _ _
    have hscale : ‖ξ‖ = τ*‖w‖ := by
      rw [← hξ,norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
    have hratio : L ≤ (2*τ)*‖w‖ := by
      rw [hscale] at hgeom
      linarith
    have hp : L^n ≤ (2*τ)^n * ‖w‖^n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hL₀.le hratio n
    calc
      _ ≤ ‖(𝓕 f) w‖ * ((2*τ)^n * ‖w‖^n) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (2*τ)^n * (‖w‖^n * ‖(𝓕 f) w‖) := by ring
      _ ≤ A := mul_le_mul_of_nonneg_left (hDecay w) (by positivity)
      _ ≤ A+B := le_add_of_nonneg_right hB
  · have hp : L^n ≤ S^n :=
      pow_le_pow_left₀ hL₀.le ((le_of_lt (lt_of_not_ge hlarge)).trans (le_max_right _ _)) n
    calc
      _ ≤ I * S^n :=
        mul_le_mul (Real.norm_fourier_le_integral_norm f w) hp (pow_nonneg hL₀.le _) hI
      _ = B := rfl
      _ ≤ A+B := le_add_of_nonneg_left hA

end TuranConvex
