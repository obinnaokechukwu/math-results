module
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptActualEvenFactorResidualEnergy
import Mathlib.Tactic.Ring

namespace TuranConvex

public theorem manuscript_actual_same_factor_residual_real_mass
    (z w F ψ : ℂ) (hF : F.im = 0) (hψ : ψ.im = 0)
    (hz : ‖z‖^2 = F.re) (hw : ‖w‖^2 = F.re) :
    let a := ((((z+w)/2).re : ℝ) : ℂ)
    let u := a-ψ
    let R := F-a^2+u^2
    (u.re)^2 ≤ R.re ∧ ‖R‖ = R.re ∧
      F.re-(ψ.re)^2 = 2*ψ.re*u.re + R.re := by
  intro a u R
  let ar := ((z+w)/2).re
  let ur := ar-ψ.re
  let rr := F.re-ar^2+ur^2
  have hFr : ((F.re : ℝ) : ℂ) = F :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hF)
  have hψr : ((ψ.re : ℝ) : ℂ) = ψ :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hψ)
  have hu : (ur : ℂ) = u := by
    change ((ar-ψ.re : ℝ):ℂ) = (ar : ℂ)-ψ
    rw [Complex.ofReal_sub,hψr]
  have hR : (rr : ℂ) = R := by
    change ((F.re-ar^2+ur^2 : ℝ):ℂ) = F-(ar : ℂ)^2+u^2
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,hFr,hu]
  have hPos : ur^2 ≤ rr :=
    (manuscript_actual_even_factor_residual_energy_majorizes_discrepancy z w F.re ψ.re hz hw).2
  have h0 : 0 ≤ rr := (sq_nonneg _).trans hPos
  have hur : u.re = ur := by rw [← hu,Complex.ofReal_re]
  have hrr : R.re = rr := by rw [← hR,Complex.ofReal_re]
  have hnorm : ‖R‖ = rr := by rw [← hR,Complex.norm_real,Real.norm_of_nonneg h0]
  refine ⟨?_,hnorm.trans hrr.symm,?_⟩
  · rw [hur,hrr]
    exact hPos
  rw [hur,hrr]
  change F.re-(ψ.re)^2 = 2*ψ.re*(ar-ψ.re) + (F.re-ar^2+(ar-ψ.re)^2)
  ring

end TuranConvex
