module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
namespace TuranConvex

/-- Exact boundary phase and amplitude conversion and scalar inversion in the
original Fourier boundary formula. The physical flux equality, positive
height, nonzero frequency and inner-product symmetry are supplied by the
actual geometric caller. -/
public theorem manuscript_actual_fourier_boundary_scalar_from_flux
    {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (t H : ℝ) (ht : t≠0) (hHeight : 0<H)
    (Q M Hs l₁ l₂ : S → ℝ) (hl : ∀ w, l₁ w=l₂ w)
    (c I : ℂ) :
    let ζ := Complex.I*Complex.ofReal (-t/H)
    let κ := fun w : S => (-t/H)*Q w
    let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
    let B := fun w : S => M w*((Hs w)⁻¹*l₁ w)
    let q := fun w : S => Q w/H
    let J := ∫ w : S, B w • e (w,1) ∂ν
    ζ*I=J →
      c*I=(Complex.I*Complex.ofReal (H/t)*c) *
        ∫ w : S, (M w/Hs w*l₂ w) •
          Complex.exp (Complex.I*Complex.ofReal (-(t*q w))) ∂ν := by
  intro ζ κ e B q J hFluxEq
  have hJ : J=∫ w : S, (M w/Hs w*l₂ w) •
        Complex.exp (Complex.I*Complex.ofReal (-(t*q w))) ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun w => ?_)
    change B w • e (w,1)=_
    have hq : κ w=-(t*q w) := by dsimp [κ,q]; ring
    have hB : B w=M w/Hs w*l₂ w := by
      dsimp [B]
      rw [hl w]
      ring
    simp only [e,hq,mul_one,hB]
  let W := Complex.I*Complex.ofReal (H/t)
  have hInv : W*ζ=1 := by
    have hr : (H/t)*(-t/H)= -1 := by field_simp [ht,hHeight.ne']
    change (Complex.I*Complex.ofReal (H/t))*
      (Complex.I*Complex.ofReal (-t/H))=1
    calc
      _ = (Complex.I*Complex.I)*Complex.ofReal ((H/t)*(-t/H)) := by
        rw [Complex.ofReal_mul]
        ring
      _ = _ := by rw [Complex.I_mul_I,hr,Complex.ofReal_neg,Complex.ofReal_one,neg_mul_neg,one_mul]
  have hIeq : I=W*J := by rw [← hFluxEq,← mul_assoc,hInv,one_mul]
  rw [hIeq,← hJ]
  change c*(W*J)=(W*c)*J
  ring

end TuranConvex
