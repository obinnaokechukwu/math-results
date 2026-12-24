module
public import TuranConvex.ManuscriptRealParamPartial
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

open Metric Set
open scoped ContDiff
namespace TuranConvex

private theorem jointPartialSmooth {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (h : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (manuscriptRealParamPartial f) := by
  apply manuscript_real_param_partial_contDiff
  rw [show (n:ℕ∞ω)+1=((n+1:ℕ):ℕ∞ω) by rw [Nat.cast_add,Nat.cast_one]]
  exact h (n+1)

private theorem jointSmoothFibre {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (p : E) :
    ContDiff ℝ n (fun x : ℝ => f (x,p)) := by
  let L : ℝ →L[ℝ] ℝ × E := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)
  have h : (fun x : ℝ => L x+((0:ℝ),p))=(fun x => (x,p)) := by
    funext x
    change (x+0,(0:E)+p)=(x,p)
    rw [add_zero,zero_add]
  have hL : ContDiff ℝ n (fun x : ℝ => L x+((0:ℝ),p)) :=
    L.contDiff.add contDiff_const
  have hcoord : ContDiff ℝ n (fun x : ℝ => (x,p)) := h ▸ hL
  exact hf.comp hcoord

/-- The actual nonstationary adjoint-row construction. The true inverse
phase derivative on the literal amplitude support is obtained from the
positive floor of its square. The literal scalar adjoint recursion
agrees with the jointly smooth row at every parameter. This contains
no measured oscillatory integral or compact angular mass estimate. -/
public theorem manuscript_joint_latitude_adjoint_rows
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (φ : ℝ × E → ℝ) (a : ℝ × E → ℂ)
    (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (ha : ∀ n : ℕ, ContDiff ℝ n a)
    (δ : ℝ) (hδ : 0<δ)
    (hLower : ∀ p ∈ V, ∀ x ∈ tsupport (fun x : ℝ => a (x,p)),
      2*δ ≤ (manuscriptRealParamPartial φ (x,p))^2) :
    ∃ γ : ℝ × E → ℝ, ∃ F : ℕ → ℝ × E → ℂ,
      (∀ j : ℕ, Continuous (F j)) ∧
      (∀ p : E, ContDiff ℝ 1 (fun x : ℝ => φ (x,p)) ∧
        (∀ n : ℕ, ContDiff ℝ n (fun x : ℝ => γ (x,p))) ∧
        (∀ n : ℕ, ContDiff ℝ n (fun x : ℝ => a (x,p)))) ∧
      (∀ p ∈ V, ∀ x ∈ tsupport (fun x : ℝ => a (x,p)),
        deriv (fun y : ℝ => φ (y,p)) x*γ (x,p)=1) ∧
      ∀ p : E, ∀ j : ℕ, (fun x : ℝ => F j (x,p)) =
        Nat.rec (fun x : ℝ => a (x,p))
          (fun _ b => deriv (fun x => Complex.ofReal (γ (x,p))*b x)) j := by
  let g := manuscriptRealParamPartial φ
  let D := fun v : ℝ × E => manuscriptPositiveSmoothFloor δ ((g v)^2)
  let γ := fun v : ℝ × E => g v/D v
  let F : ℕ → ℝ × E → ℂ := Nat.rec a
    (fun _ f => manuscriptRealParamPartial (fun v => Complex.ofReal (γ v)*f v))
  obtain ⟨hPos,hEq,hFloor⟩ := manuscript_positive_smooth_floor_data δ hδ
  have hG (n : ℕ) : ContDiff ℝ n γ :=
    (jointPartialSmooth hφ n).div ((hFloor n).comp ((jointPartialSmooth hφ n).pow 2))
      (fun v => (hPos ((g v)^2)).ne')
  have hF (j n : ℕ) : ContDiff ℝ n (F j) := by
    induction j generalizing n with
    | zero => exact ha n
    | succ j ih =>
      exact jointPartialSmooth
        (fun k => (Complex.ofRealCLM.contDiff.comp (hG k)).mul (ih k)) n
  refine ⟨γ,F,fun j => (hF j 0).continuous,?_,?_,?_⟩
  · intro p
    exact ⟨jointSmoothFibre (hφ 1) p,fun n => jointSmoothFibre (hG n) p,
      fun n => jointSmoothFibre (ha n) p⟩
  · intro p hp
    let f := fun x : ℝ => a (x,p)
    let ψ := fun x : ℝ => φ (x,p)
    let γ₀ := fun x : ℝ => γ (x,p)
    have hInv (x : ℝ) (hx : x ∈ tsupport f) : deriv ψ x*γ₀ x=1 := by
      have hDf := manuscript_real_param_partial_eq_deriv φ x p
        ((hφ 1).differentiable one_ne_zero (x,p))
      have hD : D (x,p) = (g (x,p))^2 := hEq _ (hLower p hp x hx)
      change deriv ψ x*(g (x,p)/D (x,p))=1
      have hNZ : g (x,p) ≠ 0 := by
        intro hZ
        have hActual := hLower p hp x hx
        change 2*δ ≤ (g (x,p))^2 at hActual
        rw [hZ,pow_two,mul_zero] at hActual
        linarith only [hActual,hδ]
      rw [← hDf,← mul_div_assoc,← pow_two,hD,div_self (pow_ne_zero _ hNZ)]
    exact hInv
  · intro p j
    let f := fun x : ℝ => a (x,p)
    let γ₀ := fun x : ℝ => γ (x,p)
    let F₀ : ℕ → ℝ → ℂ := Nat.rec f
      (fun _ b => deriv (fun x => Complex.ofReal (γ₀ x)*b x))
    have hFibre (k : ℕ) : (fun x : ℝ => F k (x,p))=F₀ k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        funext x
        let H := fun v : ℝ × E => Complex.ofReal (γ v)*F k v
        have hD : DifferentiableAt ℝ H (x,p) :=
          ((Complex.ofRealCLM.contDiff.comp (hG 1)).mul (hF k 1)).differentiable one_ne_zero _
        change manuscriptRealParamPartial H (x,p) =
          deriv (fun x => Complex.ofReal (γ₀ x)*F₀ k x) x
        rw [manuscript_real_param_partial_eq_deriv _ _ _ hD]
        exact congrArg (fun f₀ : ℝ → ℂ => deriv f₀ x)
          (funext (fun y => congrArg (fun r => Complex.ofReal (γ₀ y)*r) (congrFun ih y)))
    exact hFibre j

end TuranConvex
