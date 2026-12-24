module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.AngularMomentDerivatives
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public section
open MeasureTheory Filter
namespace TuranConvex
private theorem integrable_momentWeight {d : ℕ} (f : Ambient d → ℝ)
    (hf : Integrable f) (hfc : HasCompactSupport f) (w : Ambient d → ℝ) (hw : Continuous w) :
    Integrable (fun x ↦ w x*f x) := by
  let S := tsupport f
  have hz : ∀ x ∉ S, f x=0 := Function.support_subset_iff'.mp (subset_tsupport f)
  let R := max 0 (sSup (norm ∘ w '' S))
  have hb : BddAbove (norm ∘ w '' S) := (hfc.image hw.norm).bddAbove
  refine (hf.norm.const_mul R).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x∈S
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((le_csSup hb ⟨x,hx,rfl⟩).trans (le_max_right _ _))
      (norm_nonneg _)
  · simp [hz x hx]

/-- One real symmetric physical matrix describes the angular curvatures in
all scaled directions of the same compactly supported real density. -/
theorem real_angular_curvature_common_matrix {d : ℕ} (f : Ambient d → ℝ)
    (hfi : Integrable f) (hfc : HasCompactSupport f) :
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
      ((d:ℝ)+2)/2*(∫ x : Ambient d, x i*x j*f x)
    A.transpose=A ∧
      ∀ (θ : Ambient d) (h : ℝ), h≠0 →
        let F := fun t : ℝ ↦ angularFourier (fun x : Ambient d ↦ (f x:ℂ)) ((t/h) • θ);
        (-(((d:ℝ)+2)/2)*(deriv (deriv F) 0).re) =
          ((∑ i : Fin d, ∑ j : Fin d, θ i*A i j*θ j)/(h^2)) := by
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ ((d:ℝ)+2)/2*(∫ x : Ambient d, x i*x j*f x)
  change A.transpose=A ∧ _
  refine ⟨?_,?_⟩
  · ext i j
    change ((d:ℝ)+2)/2*(∫ x : Ambient d, x j*x i*f x) =
      ((d:ℝ)+2)/2*(∫ x : Ambient d, x i*x j*f x)
    congr 1
    apply integral_congr_ae;filter_upwards with x;ring
  intro θ h hh
  let ξ := h⁻¹ • θ
  let g := fun x : Ambient d ↦ (f x:ℂ)
  let F := fun t : ℝ ↦ angularFourier g ((t/h) • θ)
  have hgi : Integrable g := hfi.ofReal
  have hgc : HasCompactSupport g := by
    change HasCompactSupport (Complex.ofReal ∘ f)
    exact hfc.comp_left (by simp)
  have hLine : F=(fun t : ℝ ↦ angularFourier g (t • ξ)) := by
    funext t
    simp [F,ξ,smul_smul,div_eq_mul_inv]
  have hD : deriv (deriv F) 0 =
      ∫ x : Ambient d, (-Complex.I*(inner ℝ x ξ:ℂ))^2 *
        Complex.exp (-Complex.I*(0:ℝ)*(inner ℝ x ξ:ℂ))*g x := by
    rw [hLine]
    exact ((angularFourier_directional_derivatives g hgi hgc ξ).2 0).deriv
  have hd : (deriv (deriv F) 0).re = -(∫ x : Ambient d, (inner ℝ x ξ)^2*f x) := by
    rw [hD]
    have he : (∫ x : Ambient d, (-Complex.I*(inner ℝ x ξ:ℂ))^2 *
        Complex.exp (-Complex.I*(0:ℝ)*(inner ℝ x ξ:ℂ))*g x) =
      -Complex.ofReal (∫ x : Ambient d, (inner ℝ x ξ)^2*f x) := by
      rw [←integral_complex_ofReal,←integral_neg]
      apply integral_congr_ae;filter_upwards with x
      simp [g,Complex.I_sq,mul_pow]
    rw [he,Complex.neg_re,Complex.ofReal_re]
  have hcoord (i : Fin d) : Continuous (fun x : Ambient d ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have hI (i j : Fin d) : Integrable (fun x : Ambient d ↦ x i*x j*f x) :=
    integrable_momentWeight f hfi hfc _ ((hcoord i).mul (hcoord j))
  have hinner (x : Ambient d) : inner ℝ x ξ = h⁻¹*(∑ i : Fin d, x i*θ i) := by
    rw [show ξ=h⁻¹ • θ from rfl,inner_smul_right]
    simp [PiLp.inner_apply,mul_comm]
  let W := fun (i j : Fin d) (x : Ambient d) ↦ θ i*(x i*x j*f x)*θ j
  have hW (i j : Fin d) : Integrable (W i j) := ((hI i j).const_mul (θ i)).mul_const (θ j)
  have hx (x : Ambient d) : (inner ℝ x ξ)^2*f x = ((h^2)⁻¹)*(∑ i : Fin d, ∑ j : Fin d, W i j x) := by
    rw [hinner]
    calc
      _ = ((h^2)⁻¹)*(((∑ i : Fin d, x i*θ i)*(∑ j : Fin d, x j*θ j))*f x) := by ring
      _ = _ := by
        simp only [Finset.sum_mul,Finset.mul_sum,W]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hsum : (∫ x : Ambient d, (inner ℝ x ξ)^2*f x) =
      ((h^2)⁻¹)*(∑ i : Fin d, ∑ j : Fin d, θ i*(∫ x : Ambient d, x i*x j*f x)*θ j) := by
    simp_rw [hx]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hW i j))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ ↦ hW i j)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [W,integral_mul_const,integral_const_mul]
  change -(((d:ℝ)+2)/2)*(deriv (deriv F) 0).re = _
  rw [hd,hsum]
  calc
    _ = ((h^2)⁻¹)*(((d:ℝ)+2)/2*(∑ i : Fin d, ∑ j : Fin d, θ i*(∫ x : Ambient d, x i*x j*f x)*θ j)) := by ring
    _ = _ := by
      rw [div_eq_inv_mul (∑ i : Fin d, ∑ j : Fin d, θ i*A i j*θ j) (h^2)]
      simp only [Finset.mul_sum]
      unfold A
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
end TuranConvex
