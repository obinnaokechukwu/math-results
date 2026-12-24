module

public import TuranConvex.ManuscriptFixedPoleQuotientAfterSpecialization
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- A single bivariate quotient over the parameter ring, defined
before the specialization to θ,η. -/
@[expose] public noncomputable def manuscriptJointBivariatePoleQuotient
    {R : Type*} [CommRing R] (F : Polynomial (Polynomial R)) : Polynomial (Polynomial R) :=
  Polynomial.C (manuscriptFixedPoleQuotient (F.coeff 0))+
    Polynomial.X*Polynomial.C (manuscriptFixedPoleQuotient (F.coeff 1))+
    F.divX.divX

/-- Exact joint factor on the literal equation Z²=1−Y².
The two real pole value and transverse derivative inputs apply
only after the actual parameter specialization. The one common
quotient remains fixed over the ambient angular coordinate ring. -/
public theorem manuscript_joint_bivariate_pole_quotient_specialization
    {R : Type*} [CommRing R] (F : Polynomial (Polynomial R)) (a : R →+* ℝ) :
    let v := fun y : ℝ => (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom a)
    let e := fun y z : ℝ => (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (v y))
    (∀ ε : ℝ, |ε|=1 → e ε 0 F=0 ∧ HasDerivAt (fun z : ℝ => e ε z F) 0 0) →
    ∀ y z : ℝ, z^2=1-y^2 →
      e y z F=(1-y^2)*e y z (manuscriptJointBivariatePoleQuotient F) := by
  intro v e h y z hz
  let H := F.divX.divX
  let c₀ := F.coeff 0
  let c₁ := F.coeff 1
  let Q₀ := manuscriptFixedPoleQuotient c₀
  let Q₁ := manuscriptFixedPoleQuotient c₁
  let Z := (Polynomial.X : Polynomial (Polynomial R))
  let C := Polynomial.C (R := Polynomial R)
  have hCoeff (ε : ℝ) (hε : |ε|=1) : v ε c₀=0 ∧ v ε c₁=0 := by
    have hx := h ε hε
    let T := F.map (v ε)
    have he : (fun z : ℝ => e ε z F)=(fun z : ℝ => T.eval z) := rfl
    have hD : HasDerivAt (fun z : ℝ => T.eval z) 0 0 := by
      rw [← he]
      exact hx.2
    have hzD : T.derivative.eval 0=0 := (T.hasDerivAt (0:ℝ)).unique hD
    have h0 : T.coeff 0=0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hx.1
    have h1 : T.coeff 1=0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,Nat.zero_add,
        Nat.cast_zero,zero_add,mul_one] at hzD
      exact hzD
    have hC₀ : v ε c₀=T.coeff 0 := by simp only [T,Polynomial.coeff_map,c₀]
    have hC₁ : v ε c₁=T.coeff 1 := by simp only [T,Polynomial.coeff_map,c₁]
    exact ⟨hC₀.trans h0,hC₁.trans h1⟩
  have hPos := hCoeff 1 (abs_one : |(1:ℝ)|=1)
  have hNeg := hCoeff (-1) (by rw [abs_neg,abs_one])
  have hQ₀ : v y c₀=(1-y^2)*v y Q₀ :=
    manuscript_fixed_pole_quotient_after_specialization c₀ a hPos.1 hNeg.1 y
  have hQ₁ : v y c₁=(1-y^2)*v y Q₁ :=
    manuscript_fixed_pole_quotient_after_specialization c₁ a hPos.2 hNeg.2 y
  have hBase : F=C c₀+Z*C c₁+Z^2*H := by
    have h0 : Z*F.divX+C c₀=F := Polynomial.X_mul_divX_add F
    have h1 : Z*H+C c₁=F.divX := by
      simpa only [H,c₁,Polynomial.coeff_divX,Nat.zero_add] using Polynomial.X_mul_divX_add F.divX
    calc
      _ = Z*F.divX+C c₀ := h0.symm
      _ = Z*(Z*H+C c₁)+C c₀ := congrArg (fun T => Z*T+C c₀) h1.symm
      _ = _ := by ring
  have hC (Q : Polynomial R) : e y z (C Q)=v y Q := by
    change ((C Q).map (v y)).eval z=v y Q
    rw [Polynomial.map_C,Polynomial.eval_C]
  have hZ : e y z Z=z := by
    change ((Polynomial.X : Polynomial (Polynomial R)).map (v y)).eval z = _
    rw [Polynomial.map_X,Polynomial.eval_X]
  have hEvalF := congrArg (e y z) hBase
  simp only [map_add,map_mul,map_pow,hC,hZ] at hEvalF
  rw [hEvalF,hQ₀,hQ₁,hz]
  change _=(1-y^2)*e y z (C Q₀+Z*C Q₁+H)
  simp only [map_add,map_mul,hC,hZ]
  ring

end TuranConvex
