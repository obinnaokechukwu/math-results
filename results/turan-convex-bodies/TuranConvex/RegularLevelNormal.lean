module

public import TuranConvex.Interface
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Normalized Riesz gradient and the actual tangent form of a regular level -/

public section

open Filter
open scoped ContDiff Topology

namespace TuranConvex

/-- The Euclidean gradient is the inverse Riesz image of the actual Fréchet
derivative. This is the definition underlying Mathlib's gradient. -/
noncomputable def levelRieszGradient {d : ℕ} (Φ : Ambient d → ℝ)
    (x : Ambient d) : Ambient d :=
  (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ Φ x)

/-- The actual tangent directions of a regular level; no direction may be
introduced by a derivative bound or by the choice of a chart. -/
noncomputable def levelTangent {d : ℕ} (Φ : Ambient d → ℝ) (p : Ambient d) :
    Submodule ℝ (Ambient d) :=
  (fderiv ℝ Φ p).ker

/-- The normalized gradient for the sublevel side, totalized at zero.
At a nonzero gradient its sign is that of the outward Gauss normal. -/
noncomputable def levelOutwardUnitNormal {d : ℕ} (Φ : Ambient d → ℝ)
    (x : Ambient d) : Ambient d :=
  ‖levelRieszGradient Φ x‖⁻¹ • levelRieszGradient Φ x

/-- Sign convention: the sphere has positive form for its outward normal.
This uses the actual derivative of the Gauss field, not a Hessian proxy. -/
noncomputable def levelSecondFundamentalForm {d : ℕ} (Φ : Ambient d → ℝ)
    (p : Ambient d) (v w : levelTangent Φ p) : ℝ :=
  inner ℝ ((fderiv ℝ (levelOutwardUnitNormal Φ) p) (v : Ambient d)) (w : Ambient d)

/-- A local smooth regular boundary witness, with the actual body side
and frontier, an outward supporting normal, and positive actual normal form.
The geometric local-chart realization is a separate consequence. -/
def HasSmoothPositiveCurvatureBoundary {d : ℕ} (K : SymmetricBody d) : Prop :=
  ∀ p ∈ frontier (K.1 : Set (Ambient d)),
    ∃ Φ : Ambient d → ℝ,
      ContDiff ℝ ∞ Φ ∧ levelRieszGradient Φ p ≠ 0 ∧
      (∀ᶠ y in 𝓝 p, y ∈ (K.1 : Set (Ambient d)) ↔ Φ y ≤ Φ p) ∧
      (∀ᶠ y in 𝓝 p, y ∈ frontier (K.1 : Set (Ambient d)) ↔ Φ y = Φ p) ∧
      (∀ y ∈ (K.1 : Set (Ambient d)),
        inner ℝ (levelOutwardUnitNormal Φ p) (y - p) ≤ 0) ∧
      ∀ v : levelTangent Φ p, v ≠ 0 → 0 < levelSecondFundamentalForm Φ p v v

/-- The true differentiated-normal form on the tangent space is the Hessian
divided by the gradient length. No boundary chart or curvature inequality
is assumed. -/
theorem levelSecondFundamentalForm_eq_hessian {d : ℕ}
    {Φ : Ambient d → ℝ} {p : Ambient d}
    (hC : ContDiffAt ℝ 2 Φ p) (hgrad : levelRieszGradient Φ p ≠ 0) :
    DifferentiableAt ℝ (levelOutwardUnitNormal Φ) p ∧
      ∀ v w : levelTangent Φ p,
        levelSecondFundamentalForm Φ p v w =
          (iteratedFDeriv ℝ 2 Φ p ![(v : Ambient d), (w : Ambient d)]) /
            ‖levelRieszGradient Φ p‖ := by
  let E := Ambient d
  let J : E ≃ₗᵢ[ℝ] (E →L[ℝ] ℝ) := InnerProductSpace.toDual ℝ E
  let R : (E →L[ℝ] ℝ) →L[ℝ] E := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let g := levelRieszGradient Φ
  let c : E → ℝ := fun x ↦ ‖g x‖⁻¹
  have hF₁ : ContDiffAt ℝ 1 (fderiv ℝ Φ) p := hC.fderiv_right (by norm_num)
  have hF : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    hF₁.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ g p :=
    R.differentiableAt.comp p hF
  have hc : DifferentiableAt ℝ c p :=
    (hg.norm ℝ hgrad).inv (norm_ne_zero_iff.mpr hgrad)
  have hn := hc.hasFDerivAt.smul hg.hasFDerivAt
  change HasFDerivAt (levelOutwardUnitNormal Φ) _ p at hn
  refine ⟨hn.differentiableAt, ?_⟩
  intro v w
  have hRiesz : (fun x : E ↦ inner ℝ (g x) (w : E)) =
      (fun x : E ↦ fderiv ℝ Φ x (w : E)) := by
    funext x
    exact InnerProductSpace.toDual_symm_apply
  have hw : (fderiv ℝ Φ p) (w : E) = 0 := w.property
  have hzero : inner ℝ (g p) (w : E) = 0 :=
    (congrFun hRiesz p).trans hw
  have hwconst : DifferentiableAt ℝ (fun _ : E ↦ (w : E)) p := differentiableAt_const _
  have hHessian :
      inner ℝ ((fderiv ℝ g p) (v : E)) (w : E) =
      iteratedFDeriv ℝ 2 Φ p ![(v : E), (w : E)] := by
    calc
      _ = (fderiv ℝ (fun x : E ↦ inner ℝ (g x) (w : E)) p) (v : E) := by
        rw [fderiv_inner_apply ℝ hg hwconst, fderiv_const_apply]
        simp
      _ = (fderiv ℝ (fderiv ℝ Φ) p) (v : E) (w : E) := by
        rw [hRiesz, fderiv_clm_apply hF hwconst, fderiv_const_apply]
        simp
      _ = _ := (iteratedFDeriv_two_apply Φ p ![(v : E), (w : E)]).symm
  unfold levelSecondFundamentalForm
  rw [hn.fderiv]
  change inner ℝ (c p • (fderiv ℝ g p) (v : E) +
    (fderiv ℝ c p) (v : E) • g p) (w : E) = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hzero, mul_zero, add_zero, hHessian]
  exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm

end TuranConvex
