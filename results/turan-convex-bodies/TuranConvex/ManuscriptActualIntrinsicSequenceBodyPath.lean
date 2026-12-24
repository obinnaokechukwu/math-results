module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.Convex.Basic
import TuranConvex.CompareShapeVariationOriginalSupportHalfspaces

open Set Metric
namespace TuranConvex

/-- A convergent sequence of normalized actual support fields is
embedded in a genuine two-sided body path. All other small parameters
use the same fields at the selected index and their actual supporting
half-spaces. Large parameters use the verified body at parameter zero,
not an assumed or degenerate support model. -/
public theorem manuscript_actual_intrinsic_sequence_body_path
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℕ → Set E) (u : ℕ → ℝ) (F : ℕ → E → ℝ) (G : ℕ → E → E)
    (F₀ : E → ℝ) (G₀ : E → E) (j : ℝ → ℕ)
    (δ : ℝ) (hδ : 0 < δ)
    (hIndex : ∀ n, j (u n) = n)
    (hLarge : ∀ N : ℕ, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a → N ≤ j s)
    (hu : ∀ n, |u n| < δ)
    (hOrg : ∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ (K n).Nonempty)
    (hSupport : ∀ n x, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K n) = 1+u n*F n x)
    (hTan : ∀ n x, ‖x‖ = 1 → inner ℝ (G n x) x = 0)
    (hDeriv : ∀ n x, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F n ((v:E) + Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G n x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hCont : ∀ n, ContinuousOn (G n) (sphere (0:E) 1))
    (hLimF : ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ sphere (0:E) 1,
      |F n x-F₀ x| < e)
    (hLimG : ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ sphere (0:E) 1,
      ‖G n x-G₀ x‖ < e) :
    let S := sphere (0:E) 1
    let B := fun (n : ℕ) (s : ℝ) => {z : E | ∀ x : S, inner ℝ z x.val ≤ 1+s*F n x.val}
    (∀ n s, |s| < δ →
      IsCompact (B n s) ∧ Convex ℝ (B n s) ∧
      (∀ z ∈ B n s, -z ∈ B n s) ∧ (interior (B n s)).Nonempty ∧
      ∀ x : E, ‖x‖ = 1 →
        sSup ((fun z : E => inner ℝ z x) '' B n s) = 1+s*F n x) →
    ∃ (K' : ℝ → Set E) (F' : ℝ → E → ℝ) (G' : ℝ → E → E),
      (∀ n, K' (u n) = K n) ∧
      (∀ s : ℝ, s ≠ 0 → IsCompact (K' s) ∧ Convex ℝ (K' s) ∧
        (∀ z ∈ K' s, -z ∈ K' s) ∧ (interior (K' s)).Nonempty) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G' s x) x = 0) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
        (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          F' s ((v:E) + Real.sqrt (1-‖(v:E)‖^2) • x))
        ((innerSL ℝ (G' s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        ∀ x ∈ S, |F' s x-F₀ x| < e) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        ∀ x ∈ S, ‖G' s x-G₀ x‖ < e) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
        sSup ((fun z : E => inner ℝ z x) '' K' s) = 1+s*F' s x) ∧
      (∀ s : ℝ, s ≠ 0 → ContinuousOn (G' s) S) := by
  intro S B hBody
  let K' (s : ℝ) := if |s| < δ then B (j s) s else B 0 0
  let F' (s : ℝ) := if |s| < δ then F (j s) else 0
  let G' (s : ℝ) := if |s| < δ then G (j s) else 0
  have hzero : |(0:ℝ)| < δ := by simpa only [abs_zero] using hδ
  have hB0 := hBody 0 0 hzero
  refine ⟨K',F',G',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    rw [show K' (u n) = B n (u n) by simp only [K',ite_eq_left (hu n),hIndex]]
    ext z
    rw [compareShapeVariation_mem_originalSupportHalfspaces
      (K n) (hOrg n).1 (hOrg n).2.2 (hOrg n).2.1 z]
    constructor
    · intro hz x hx
      have hx' := hz ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
      exact hx'.trans_eq (hSupport n x hx).symm
    · intro hz x
      have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
      exact (hz x.val hx).trans_eq (hSupport n x.val hx)
  · intro s _
    by_cases hs : |s| < δ
    · rw [show K' s = B (j s) s from ite_eq_left hs]
      exact ⟨(hBody _ _ hs).1,(hBody _ _ hs).2.1,(hBody _ _ hs).2.2.1,(hBody _ _ hs).2.2.2.1⟩
    · rw [show K' s = B 0 0 from ite_eq_right hs]
      exact ⟨hB0.1,hB0.2.1,hB0.2.2.1,hB0.2.2.2.1⟩
  · intro s _ x hx
    by_cases hs : |s| < δ
    · rw [show G' s = G (j s) from ite_eq_left hs]
      exact hTan _ x hx
    · rw [show G' s = 0 from ite_eq_right hs]
      simp only [Pi.zero_apply,inner_zero_left]
  · intro s _ x hx
    by_cases hs : |s| < δ
    · rw [show F' s = F (j s) from ite_eq_left hs,show G' s = G (j s) from ite_eq_left hs]
      exact hDeriv _ x hx
    · rw [show F' s = 0 from ite_eq_right hs,show G' s = 0 from ite_eq_right hs]
      simp only [Pi.zero_apply,map_zero,ContinuousLinearMap.zero_comp]
      exact hasFDerivAt_const 0 _
  · intro e he
    obtain ⟨N,hN⟩ := hLimF e he
    obtain ⟨a,ha,hj⟩ := hLarge N
    refine ⟨min a δ,lt_min ha hδ,?_⟩
    intro s hs hsmall x hx
    rw [show F' s = F (j s) from ite_eq_left (lt_of_lt_of_le hsmall (min_le_right _ _))]
    exact hN _ (hj s hs (lt_of_lt_of_le hsmall (min_le_left _ _))) x hx
  · intro e he
    obtain ⟨N,hN⟩ := hLimG e he
    obtain ⟨a,ha,hj⟩ := hLarge N
    refine ⟨min a δ,lt_min ha hδ,?_⟩
    intro s hs hsmall x hx
    rw [show G' s = G (j s) from ite_eq_left (lt_of_lt_of_le hsmall (min_le_right _ _))]
    exact hN _ (hj s hs (lt_of_lt_of_le hsmall (min_le_left _ _))) x hx
  · intro s _ x hx
    by_cases hs : |s| < δ
    · rw [show K' s = B (j s) s from ite_eq_left hs,show F' s = F (j s) from ite_eq_left hs]
      exact (hBody _ _ hs).2.2.2.2 x hx
    · rw [show K' s = B 0 0 from ite_eq_right hs,show F' s = 0 from ite_eq_right hs]
      simpa only [zero_mul,add_zero,Pi.zero_apply,mul_zero] using hB0.2.2.2.2 x hx
  · intro s _
    by_cases hs : |s| < δ
    · rw [show G' s = G (j s) from ite_eq_left hs]
      exact hCont _
    · rw [show G' s = 0 from ite_eq_right hs]
      exact continuousOn_const

end TuranConvex
