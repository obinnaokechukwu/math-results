module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import TuranConvex.ManuscriptUnitHalfspaceBodyFromBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Metric

namespace TuranConvex

/-- Activation of a genuine support field with a uniform normal gap.
The body is the literal intersection of its supporting half-spaces;
the prescribed support is attained at the actual tangent normal map.
The result works for either sign of s. -/
public theorem manuscript_actual_intrinsic_support_body_from_gap_uniform
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (F : E → ℝ) (G : E → E) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hFval : ∀ x : E, ‖x‖ = 1 → |F x| ≤ B)
    (hEven : ∀ x : E, F (-x) = F x)
    (hGtan : ∀ x : E, ‖x‖ = 1 → inner ℝ (G x) x = 0)
    (hGap : ∀ θ ω : E, ‖θ‖ = 1 → ‖ω‖ = 1 →
      |F ω-inner ℝ (F θ • θ+G θ) ω| ≤ C*(1-inner ℝ θ ω)) :
    let S := sphere (0:E) 1
    let h := fun (s : ℝ) (θ : E) => 1+s*F θ
    let X := fun (s : ℝ) (θ : E) => θ+s • (F θ • θ+G θ)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h s θ.val}
    ∀ s : ℝ, |s| < (1/2)/(B+C+1) →
      IsCompact (K s) ∧ Convex ℝ (K s) ∧ (∀ x ∈ K s, -x ∈ K s) ∧
      (interior (K s)).Nonempty ∧ closedBall (0:E) (1/2) ⊆ K s ∧
      K s ⊆ closedBall 0 2 ∧
      (∀ θ : S, X s θ.val ∈ K s ∧
        inner ℝ (X s θ.val) θ.val = h s θ.val ∧
        sSup ((fun x : E => inner ℝ x θ.val) '' K s) = h s θ.val) := by
  intro S h X K
  have hpos : 0 < B+C+1 := by linarith
  intro s hs
  have hh := (lt_div_iff₀ hpos).mp hs
  have hsB : |s| *B ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith : B ≤ B+C+1) (abs_nonneg s)).trans hh.le
  have hsC : |s| *C ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith : C ≤ B+C+1) (abs_nonneg s)).trans hh.le
  have hBounds (θ : E) (hθ : ‖θ‖ = 1) : 1/2 ≤ h s θ ∧ h s θ ≤ 2 := by
    have ha : |s*F θ| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hFval θ hθ) (abs_nonneg s)).trans hsB
    change 1/2 ≤ 1+s*F θ ∧ 1+s*F θ ≤ 2
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  have hEven' (θ : E) : h s (-θ) = h s θ := by
    dsimp only [h]
    rw [hEven]
  obtain ⟨hCompact,hConv,hSym,hInt,hLow,hTop⟩ :=
    manuscript_unit_halfspace_body_from_bounds (h s) hEven' hBounds
  have hn (θ : S) : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hOwned (θ : S) : X s θ.val ∈ K s := by
    intro ω
    let c := inner ℝ θ.val ω.val
    have hc : 0 ≤ 1-c := by
      apply sub_nonneg.mpr
      exact (le_abs_self c).trans (by simpa only [c,hn θ,hn ω,mul_one] using abs_real_inner_le_norm θ.val ω.val)
    let R := F ω.val-inner ℝ (F θ.val • θ.val+G θ.val) ω.val
    have hR : |R| ≤ C*(1-c) := hGap θ.val ω.val (hn θ) (hn ω)
    have hsR : |s*R| ≤ (1/2)*(1-c) := by
      rw [abs_mul]
      calc
        _ ≤ |s| *(C*(1-c)) := mul_le_mul_of_nonneg_left hR (abs_nonneg s)
        _ = (|s| *C)*(1-c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsC hc
    have hEq : h s ω.val-inner ℝ (X s θ.val) ω.val = (1-c)+s*R := by
      dsimp only [h,X,c,R]
      rw [inner_add_left,real_inner_smul_left]
      ring
    have hD : 0 ≤ (1-c)+s*R := by linarith [(abs_le.mp hsR).1]
    apply sub_nonneg.mp
    rw [hEq]
    exact hD
  have hSelf (θ : S) : inner ℝ (X s θ.val) θ.val = h s θ.val := by
    have ht : inner ℝ θ.val θ.val = 1 := by rw [real_inner_self_eq_norm_sq,hn θ,one_pow]
    dsimp only [X,h]
    rw [inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,ht,hGtan θ.val (hn θ)]
    ring
  refine ⟨hCompact,hConv,hSym,hInt,hLow,hTop,?_⟩
  intro θ
  have hMax : IsGreatest ((fun x : E => inner ℝ x θ.val) '' K s) (h s θ.val) := by
    refine ⟨⟨X s θ.val,hOwned θ,hSelf θ⟩,?_⟩
    rintro r ⟨x,hx,rfl⟩
    exact hx θ
  exact ⟨hOwned θ,hSelf θ,hMax.csSup_eq⟩

end TuranConvex
