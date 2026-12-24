module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

open MeasureTheory
namespace TuranConvex

/-- The literal physical cutoff equality is the same weighted radial
phase cutoff identity after exact complex phase and real-smul algebra.
The actual product measure comes from the caller unchanged. -/
public theorem manuscript_actual_weighted_cutoff_flux_from_physical_equality
    {S : Type*} [MeasurableSpace S] (ρ : Measure (S × ℝ))
    (d : ℕ) (a : ℝ) (q M H : S → ℝ) (C D : ℝ → ℝ) :
    let ζ := Complex.I*Complex.ofReal a
    let κ := fun w : S => a*q w
    let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
    let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
    let B := fun w : S => M w*H w
    (ζ*(∫ v : S × ℝ, (v.2^d*M v.1) •
      (Complex.exp (ζ*Complex.ofReal (v.2*q v.1))*Complex.ofReal (C v.2)) ∂ρ) =
      ∫ v : S × ℝ, (v.2^d*M v.1) •
      (Complex.exp (ζ*Complex.ofReal (v.2*q v.1))*Complex.ofReal (D v.2*H v.1)) ∂ρ) →
    ζ*(∫ v : S × ℝ, M v.1 • (C v.2 • f v) ∂ρ) =
      ∫ v : S × ℝ, B v.1 • (D v.2 • f v) ∂ρ := by
  intro ζ κ e f B hActual
  let Iε := ∫ v : S × ℝ, M v.1 • (C v.2 • f v) ∂ρ
  let Jε := ∫ v : S × ℝ, B v.1 • (D v.2 • f v) ∂ρ
  have hPhase (v : S × ℝ) :
      Complex.exp (ζ*Complex.ofReal (v.2*q v.1))=e v := by
    change Complex.exp ((Complex.I*Complex.ofReal a)*Complex.ofReal (v.2*q v.1))=_
    unfold e κ
    rw [mul_assoc,← Complex.ofReal_mul]
    have hr : a*(v.2*q v.1)=(a*q v.1)*v.2 := by ring
    rw [hr]
  have hU : Iε = ∫ v : S × ℝ, (v.2^d*M v.1) •
      (Complex.exp (ζ*Complex.ofReal (v.2*q v.1))*Complex.ofReal (C v.2)) ∂ρ := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    change M v.1 • (C v.2 • f v) = (v.2^d*M v.1) •
      (Complex.exp (ζ*Complex.ofReal (v.2*q v.1))*Complex.ofReal (C v.2))
    rw [hPhase v]
    simp only [f,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hV : Jε = ∫ v : S × ℝ, (v.2^d*M v.1) •
      (Complex.exp (ζ*Complex.ofReal (v.2*q v.1))*Complex.ofReal (D v.2*H v.1)) ∂ρ := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    change B v.1 • (D v.2 • f v) = (v.2^d*M v.1) •
      (Complex.exp (ζ*Complex.ofReal (v.2*q v.1))*Complex.ofReal (D v.2*H v.1))
    rw [hPhase v]
    simp only [B,f,Complex.real_smul,Complex.ofReal_mul]
    ring
  change ζ*Iε=Jε
  rw [hU,hV]
  exact hActual

end TuranConvex
