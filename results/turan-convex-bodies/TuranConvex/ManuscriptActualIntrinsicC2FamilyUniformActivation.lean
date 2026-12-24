module
public import TuranConvex.ManuscriptActualIntrinsicC2FieldsUniformChordal
public import TuranConvex.ManuscriptActualIntrinsicSupportBodyFromGapUniform
import TuranConvex.ManuscriptIntrinsicSupportFieldNormalGap
import Mathlib.Tactic.Positivity

open Set Metric
namespace TuranConvex

/-- Uniform activation and continuity of actual intrinsic C² support
fields. This is the precise common body-path radius needed after
extracting a compact C¹ subsequence. -/
public theorem manuscript_actual_intrinsic_C2_family_uniform_activation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (F : ℕ → E → ℝ) (G : ℕ → E → E) (B M H : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hFval : ∀ n x, ‖x‖ = 1 → |F n x| ≤ B)
    (hGval : ∀ n x, ‖x‖ = 1 → ‖G n x‖ ≤ M)
    (hEven : ∀ n x, F n (-x) = F n x)
    (hTan : ∀ n x, ‖x‖ = 1 → inner ℝ (G n x) x = 0)
    (hDeriv : ∀ n x, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F n ((v:E) + Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G n x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0)
    (hHess : ∀ n x, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G n ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ H*‖z‖) :
    let S := sphere (0:E) 1
    let K := fun (n : ℕ) (s : ℝ) => {z : E | ∀ x : S, inner ℝ z x.val ≤ 1+s*F n x.val}
    (∀ n, ContinuousOn (G n) S) ∧
    ∃ δ > 0, ∀ n s, |s| < δ →
      IsCompact (K n s) ∧ Convex ℝ (K n s) ∧
      (∀ z ∈ K n s, -z ∈ K n s) ∧ (interior (K n s)).Nonempty ∧
      ∀ x : E, ‖x‖ = 1 →
        sSup ((fun z : E => inner ℝ z x) '' K n s) = 1+s*F n x := by
  intro S K
  let L := max (max (2*B) (2*M)) (max (2*M) (2*(M+H)))
  have hChord (n : ℕ) := manuscript_actual_intrinsic_C2_fields_uniform_chordal
    (F n) (G n) B M H hB hM hH (hFval n) (hGval n) (hTan n) (hDeriv n) (hHess n)
  have hL : 0 ≤ L := (hChord 0).1
  have hLip (n : ℕ) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ‖G n y-G n x‖ ≤ L*‖y-x‖ := ((hChord n).2 x y hx hy).2
  have hCont (n : ℕ) : ContinuousOn (G n) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : LipschitzWith (Real.toNNReal L) (fun x : S => G n x.val) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (G n x.val) (G n y.val) ≤ (Real.toNNReal L : ℝ) * dist x.val y.val
      rw [Real.coe_toNNReal _ hL,dist_eq_norm,dist_eq_norm]
      exact hLip n y.val x.val (mem_sphere_zero_iff_norm.mp y.property)
        (mem_sphere_zero_iff_norm.mp x.property)
    exact h.continuous
  let C := 17*B+20*M+4*L
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let δ := (1/2:ℝ)/(B+C+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨hCont,δ,hδ,?_⟩
  intro n s hs
  have hGap := manuscript_intrinsic_support_field_normal_gap
    (F n) (G n) B M L hB hM hL (hFval n) (hGval n) (hTan n) (hDeriv n) (hLip n)
  obtain ⟨hCompact,hConv,hSym,hInt,_,_,hSupport⟩ :=
    manuscript_actual_intrinsic_support_body_from_gap_uniform
      (F n) (G n) B C hB hC (hFval n) (hEven n) (hTan n) hGap s hs
  exact ⟨hCompact,hConv,hSym,hInt,
    fun x hx => (hSupport ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩).2.2⟩

end TuranConvex
