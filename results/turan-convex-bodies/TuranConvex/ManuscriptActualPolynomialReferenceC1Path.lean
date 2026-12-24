module
public import TuranConvex.ManuscriptActualPolynomialSupportBodies
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.ManuscriptActualPolynomialIntrinsicChartDerivative
import Mathlib.Analysis.Normed.Module.Convex

open Set Metric
namespace TuranConvex

/-- The actual local polynomial support bodies produce an honest globally
defined original C¹ path by taking the unit ball and zero fields outside
the common small neighborhood. The original local family is unchanged,
and no continuity in the parameter away from zero is needed or assumed. -/
public theorem manuscript_actual_polynomial_reference_C1_path
    (d : ℕ) (P : MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ z : Fin (d+1) → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun x:E => MvPolynomial.eval x.ofLp P
    let V := compareShapeVariation_polynomialTangentGradient (d+1) P
    let L := fun s : ℝ => {x:E | ∀ θ:S, inner ℝ x θ.val ≤ 1+s*p θ.val}
    ∃ δ > 0,
      let K := fun s : ℝ => if |s| < δ then L s else closedBall (0:E) 1
      let F := fun (s : ℝ) (x:E) => if |s| < δ then p x else 0
      let G := fun (s : ℝ) (x:E) => if |s| < δ then V x else 0
      (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
        (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
        (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
        ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) ∧
      ContinuousOn p (sphere (0:E) 1) ∧ ContinuousOn V (sphere (0:E) 1) ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ' →
        ∀ x ∈ sphere (0:E) 1, |F s x-p x| < ε) ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ' →
        ∀ x ∈ sphere (0:E) 1, ‖G s x-V x‖ < ε) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
        sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) ∧
      (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) (sphere (0:E) 1)) ∧
      (∀ s : ℝ, |s| < δ → K s = L s ∧ F s = p ∧ G s = V) := by
  intro E S p V L
  obtain ⟨δ,hδ,hLocal⟩ := manuscript_actual_polynomial_support_bodies (d+1) P he
  let B := closedBall (0:E) 1
  let K (s:ℝ) := if |s|<δ then L s else B
  let F (s:ℝ) (x:E) := if |s|<δ then p x else 0
  let G (s:ℝ) (x:E) := if |s|<δ then V x else 0
  have hpC : Continuous p := (compareShapeVariation_euclideanPolynomial_contDiff (d+1) P).continuous
  have hVC : Continuous V := (compareShapeVariation_polynomialTangentGradient_properties (d+1) P).1
  have hVt : ∀ x:E, ‖x‖=1 → inner ℝ (V x) x=0 :=
    (compareShapeVariation_polynomialTangentGradient_properties (d+1) P).2
  have hB : IsCompact B ∧ Convex ℝ B ∧ (∀ z ∈ B,-z ∈ B) ∧ (interior B).Nonempty := by
    refine ⟨isCompact_closedBall (0:E) 1,convex_closedBall _ _,?_,?_⟩
    · intro z hz
      apply mem_closedBall_zero_iff.mpr
      rw [norm_neg]
      exact mem_closedBall_zero_iff.mp hz
    · exact ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  have hBS (x:E) (hx:‖x‖=1) : sSup ((fun z:E => inner ℝ z x) '' B)=1 := by
    have hBound : ∀ y ∈ B, inner ℝ y x ≤ 1 := by
      intro y hy
      have h := real_inner_le_norm y x
      rw [hx,mul_one] at h
      exact h.trans (mem_closedBall_zero_iff.mp hy)
    have hxB : x ∈ B := mem_closedBall_zero_iff.mpr hx.le
    have hImage : (1:ℝ) ∈ (fun z:E => inner ℝ z x) '' B := by
      refine ⟨x,hxB,?_⟩
      change inner ℝ x x = 1
      rw [real_inner_self_eq_norm_sq,hx,one_pow]
    have hUpper : BddAbove ((fun z:E => inner ℝ z x) '' B) := ⟨1,by
      rintro _ ⟨y,hy,rfl⟩
      exact hBound y hy⟩
    exact le_antisymm (csSup_le ⟨1,hImage⟩ (by
      rintro _ ⟨y,hy,rfl⟩
      exact hBound y hy)) (le_csSup hUpper hImage)
  refine ⟨δ,hδ,?_⟩
  change (∀ s:ℝ,s≠0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
    (∀ z∈K s,-z∈K s) ∧ (interior (K s)).Nonempty) ∧
    (∀ s:ℝ,s≠0 → ∀ x:E, ‖x‖=1 → inner ℝ (G s x) x=0) ∧
    (∀ s:ℝ,s≠0 → ∀ x:E, ‖x‖=1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) ∧
    ContinuousOn p (sphere (0:E) 1) ∧ ContinuousOn V (sphere (0:E) 1) ∧
    (∀ ε>0, ∃ δ'>0, ∀ s:ℝ,s≠0 → |s|<δ' → ∀ x∈sphere (0:E) 1, |F s x-p x|<ε) ∧
    (∀ ε>0, ∃ δ'>0, ∀ s:ℝ,s≠0 → |s|<δ' → ∀ x∈sphere (0:E) 1, ‖G s x-V x‖<ε) ∧
    (∀ s:ℝ,s≠0 → ∀ x:E, ‖x‖=1 →
      sSup ((fun z:E => inner ℝ z x) '' K s)=1+s*F s x) ∧
    (∀ s:ℝ,s≠0 → ContinuousOn (G s) (sphere (0:E) 1)) ∧
    (∀ s:ℝ, |s|<δ → K s=L s ∧ F s=p ∧ G s=V)
  refine ⟨?_,?_,?_,hpC.continuousOn,hVC.continuousOn,?_,?_,?_,?_,?_⟩
  · intro s _
    by_cases hs : |s|<δ
    · obtain ⟨hc,hcv,hSym,hi,_,_,_,_,_⟩ := hLocal s hs
      simpa only [K,ite_eq_left hs] using (show IsCompact (L s) ∧ Convex ℝ (L s) ∧
        (∀ z∈L s,-z∈L s) ∧ (interior (L s)).Nonempty from ⟨hc,hcv,hSym,hi⟩)
    · simpa only [K,ite_eq_right hs] using hB
  · intro s _ x hx
    by_cases hs : |s|<δ
    · simpa only [G,ite_eq_left hs] using hVt x hx
    · simp only [G,ite_eq_right hs,inner_zero_left]
  · intro s _ x _
    by_cases hs : |s|<δ
    · simpa only [F,G,ite_eq_left hs,p,V] using
        manuscript_actual_polynomial_intrinsic_chart_derivative (d+1) P x
    · simp only [F,G,ite_eq_right hs,map_zero,ContinuousLinearMap.zero_comp]
      exact hasFDerivAt_const (0:ℝ) _
  · intro ε hε
    refine ⟨δ,hδ,?_⟩
    intro s _ hs x _
    simpa only [F,ite_eq_left hs,sub_self,abs_zero] using hε
  · intro ε hε
    refine ⟨δ,hδ,?_⟩
    intro s _ hs x _
    simpa only [G,ite_eq_left hs,sub_self,norm_zero] using hε
  · intro s _ x hx
    by_cases hs : |s|<δ
    · let θ : S := ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      have hh := ((hLocal s hs).2.2.2.2.2.2.1 θ).2.2
      simpa only [K,F,ite_eq_left hs,θ] using hh
    · rw [show K s=B from ite_eq_right hs,show F s x=0 from ite_eq_right hs,hBS x hx,mul_zero,add_zero]
  · intro s _
    by_cases hs : |s|<δ
    · simpa only [G,ite_eq_left hs] using hVC.continuousOn
    · simpa only [G,ite_eq_right hs] using (continuous_const : Continuous (fun _ : E => (0:E))).continuousOn
  · intro s hs
    exact ⟨ite_eq_left hs,funext (fun _ => ite_eq_left hs),funext (fun _ => ite_eq_left hs)⟩

end TuranConvex
