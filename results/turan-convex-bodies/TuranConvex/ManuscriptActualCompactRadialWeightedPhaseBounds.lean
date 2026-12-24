module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Bounded
import TuranConvex.ManuscriptActualRadialWeightedPhaseBoundaryLipschitz

open Set
namespace TuranConvex

/-- The actual weighted radial phase on a compact angular domain is
jointly continuous, bounded by one on the unit cutoff, and has a uniform
radial boundary Lipschitz constant. -/
public theorem manuscript_actual_compact_radial_weighted_phase_bounds
    {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (d : ℕ) (κ : S → ℝ) (hκ : Continuous κ) :
    let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
    let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
    Continuous f ∧ ∃ L : ℝ, 0≤L ∧
      (∀ w : S, ∀ r ∈ Ioc (0:ℝ) 1, ‖f (w,r)‖≤1) ∧
      (∀ w : S, ∀ r ∈ Icc (0:ℝ) 1, ‖f (w,r)-f (w,1)‖≤L*(1-r)) := by
  intro e f
  have hec : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((hκ.comp continuous_fst).mul continuous_snd)))
  have hfc : Continuous f := (Complex.continuous_ofReal.comp (continuous_snd.pow d)).mul hec
  obtain ⟨R,hR⟩ := (isCompact_univ : IsCompact (univ : Set S)).exists_bound_of_continuousOn hκ.continuousOn
  let R₀ := max R 0
  let L := (d:ℝ)+R₀
  have hL : 0≤L := add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hR₀ (w : S) : |κ w|≤R₀ := by
    have hRaw : |κ w|≤R := by simpa only [Real.norm_eq_abs] using hR w (mem_univ w)
    exact hRaw.trans (le_max_left _ _)
  have hAbs (w : S) (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) : ‖f (w,r)‖≤1 := by
    change ‖Complex.ofReal (r^d)*Complex.exp (Complex.I*Complex.ofReal (κ w*r))‖≤1
    rw [norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.1.le _)]
    exact pow_le_one₀ hr.1.le hr.2
  have hLip (w : S) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
      ‖f (w,r)-f (w,1)‖≤L*(1-r) := by
    have h := manuscript_actual_radial_weighted_phase_boundary_lipschitz d (κ w) r hr.1 hr.2
    change ‖Complex.ofReal (r^d)*e (w,r)-Complex.ofReal ((1:ℝ)^d)*e (w,1)‖≤_
    rw [one_pow,Complex.ofReal_one,one_mul]
    have hLwide : (d:ℝ)+|κ w|≤L := by
      change (d:ℝ)+|κ w|≤(d:ℝ)+R₀
      exact add_le_add_right (hR₀ w) (d:ℝ)
    exact h.trans (mul_le_mul_of_nonneg_right hLwide (sub_nonneg.mpr hr.2))
  exact ⟨hfc,L,hL,hAbs,hLip⟩

end TuranConvex
