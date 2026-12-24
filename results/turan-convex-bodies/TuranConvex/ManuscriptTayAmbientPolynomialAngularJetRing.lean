module

public import TuranConvex.ManuscriptAngularJetPolynomialGenerators
public import Mathlib.Algebra.MvPolynomial.Eval

open Set Filter
open scoped BigOperators ContDiff Topology

namespace TuranConvex

/-- Convert the fixed ambient polynomial in the pair (observer, normal)
into one angular polynomial with observer-dependent coefficients,
in the authentic original AngularJetPolynomials coefficient ring. -/
@[expose] public noncomputable def manuscriptTayAngularPolynomial
    {Θ σ : Type} (d : Θ → σ → ℝ) :
    MvPolynomial (Bool×σ) ℝ →+* MvPolynomial σ (Θ→ℝ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Pi.constRingHom Θ ℝ))
    (fun i => if i.1 then MvPolynomial.X i.2 else MvPolynomial.C (fun θ => d θ i.2))

public theorem manuscript_tay_angular_polynomial_eval
    {Θ σ : Type} (d : Θ → σ → ℝ) (θ : Θ) (w : σ → ℝ)
    (P : MvPolynomial (Bool×σ) ℝ) :
    MvPolynomial.eval₂ (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w
      (manuscriptTayAngularPolynomial d P) =
      MvPolynomial.eval (fun i : Bool×σ => if i.1 then w i.2 else d θ i.2) P := by
  have H : (MvPolynomial.eval₂Hom (Pi.evalRingHom (fun _ : Θ => ℝ) θ) w).comp
      (manuscriptTayAngularPolynomial d) =
      MvPolynomial.eval (fun i : Bool×σ => if i.1 then w i.2 else d θ i.2) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [manuscriptTayAngularPolynomial,MvPolynomial.eval₂Hom_C]
    · intro i
      rcases i with ⟨b,i⟩
      cases b <;> simp [manuscriptTayAngularPolynomial,MvPolynomial.eval₂Hom_X']
  exact DFunLike.congr_fun H P

/-- A genuinely fixed ambient row with a smooth scalar parameter
factor yields the original historical angular jet predicate. -/
public theorem manuscript_tay_ambient_separated_angular_jet
    {Θ : Type} {D : ℕ} (W : Set (Fin D→ℝ)) (d : Θ→Fin D→ℝ)
    (U : Θ→ℝ→ℝ) (P : MvPolynomial (Bool×Fin D) ℝ)
    (hU : ∀ θ (n : ℕ), ContDiffAt ℝ n (U θ) 0) :
    ManuscriptAngularJetPolynomials W (fun θ w s =>
      U θ s*MvPolynomial.eval (fun i : Bool×Fin D => if i.1 then w i.2 else d θ i.2) P) := by
  have H := manuscript_separated_angular_jet_polynomials W U
    (manuscriptTayAngularPolynomial d P) hU
  simpa only [manuscript_tay_angular_polynomial_eval] using H

end TuranConvex
