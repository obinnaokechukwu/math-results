module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

open Set
namespace TuranConvex

/-- Normalization of the actual support difference by a positive
C² scale. A bound s on its value, intrinsic gradient and covariant
Hessian becomes a bound one on the actual normalized fields.
Evenness is proved from the original symmetric body, not presumed. -/
public theorem manuscript_actual_intrinsic_C2_support_normalization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (hSym : ∀ z ∈ K, -z ∈ K)
    (G : E → E) (s : ℝ) (hs : 0 < s) :
    let h := fun x : E => sSup ((fun z : E => inner ℝ z x) '' K)
    (∀ x : E, ‖x‖ = 1 → |h x-1| ≤ s) →
    (∀ x : E, ‖x‖ = 1 → ‖G x‖ ≤ s) →
    (∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0) →
    (∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        h ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    (∀ x : E, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ s*‖z‖) →
    let F' := fun x : E => s⁻¹*(h x-1)
    let G' := fun x : E => s⁻¹ • G x
    (∀ x : E, h x = 1+s*F' x) ∧
    (∀ x : E, ‖x‖ = 1 → |F' x| ≤ 1) ∧
    (∀ x : E, ‖x‖ = 1 → ‖G' x‖ ≤ 1) ∧
    (∀ x : E, F' (-x) = F' x) ∧
    (∀ x : E, ‖x‖ = 1 → inner ℝ (G' x) x = 0) ∧
    (∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F' ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G' x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) ∧
    (∀ x : E, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G' ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ 1*‖z‖) := by
  intro h hVal hG hTan hDeriv hHess F' G'
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    dsimp only [F']
    rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
    ring
  · intro x hx
    change |s⁻¹*(h x-1)| ≤ 1
    rw [abs_mul,abs_of_nonneg hsinv]
    exact (mul_le_mul_of_nonneg_left (hVal x hx) hsinv).trans_eq (inv_mul_cancel₀ hs.ne')
  · intro x hx
    change ‖s⁻¹ • G x‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hsinv]
    exact (mul_le_mul_of_nonneg_left (hG x hx) hsinv).trans_eq (inv_mul_cancel₀ hs.ne')
  · intro x
    have hImg : ((fun z : E => inner ℝ z (-x)) '' K) = ((fun z : E => inner ℝ z x) '' K) := by
      ext a
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨-z,hSym z hz,by
          change inner ℝ (-z) x = inner ℝ z (-x)
          rw [inner_neg_left,inner_neg_right]⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨-z,hSym z hz,by
          change inner ℝ (-z) (-x) = inner ℝ z x
          rw [inner_neg_left,inner_neg_right,neg_neg]⟩
    dsimp only [F',h]
    rw [hImg]
  · intro x hx
    change inner ℝ (s⁻¹ • G x) x = 0
    rw [real_inner_smul_left,hTan x hx,mul_zero]
  · intro x hx
    have hD := ((hDeriv x hx).sub_const 1).const_smul s⁻¹
    have hEq :
        ((innerSL ℝ (G' x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) =
        s⁻¹ • ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) := by
      ext z
      change inner ℝ (s⁻¹ • G x) (z:E) = s⁻¹*inner ℝ (G x) (z:E)
      exact real_inner_smul_left _ _ _
    rw [hEq]
    exact hD
  · intro x hx
    obtain ⟨A,hA,hBound⟩ := hHess x hx
    refine ⟨s⁻¹ • A,hA.const_smul s⁻¹,?_⟩
    intro z
    have hEq : s⁻¹ • A z-inner ℝ x (s⁻¹ • A z) • x =
        s⁻¹ • (A z-inner ℝ x (A z) • x) := by
      rw [real_inner_smul_right,smul_sub,smul_smul]
    change ‖s⁻¹ • A z-inner ℝ x (s⁻¹ • A z) • x‖ ≤ _
    rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hsinv]
    calc
      _ ≤ s⁻¹*(s*‖z‖) := mul_le_mul_of_nonneg_left (hBound z) hsinv
      _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hs.ne']

end TuranConvex
