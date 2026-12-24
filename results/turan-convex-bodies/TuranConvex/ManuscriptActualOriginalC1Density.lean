module
public import TuranConvex.ManuscriptActualEvenC1PolynomialDensity
import TuranConvex.CompareShapeVariationOriginalSupportRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open MeasureTheory Metric Set
namespace TuranConvex

/-- The original support path's limiting fields lie in the C¹ closure
of globally even polynomials. No independently assumed differentiability
or parity of the limit is needed: approximate one sufficiently near
nonzero member of the actual C¹ body path. -/
theorem manuscript_actual_original_C1_density
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) (sphere (0:E) 1)) →
    ∀ ε > 0, ∃ P : MvPolynomial (Fin (d+1)) ℝ,
      (∀ z : Fin (d+1) → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) ∧
      (∀ x : sphere (0:E) 1, |MvPolynomial.eval x.val.ofLp P-F₀ x.val| < ε ∧
        ‖compareShapeVariation_polynomialTangentGradient (d+1) P x.val-G₀ x.val‖ < ε) := by
  intro E hK htan hF hv hg hSupport hGc ε hε
  let S := sphere (0:E) 1
  have hHalf : 0 < ε/2 := half_pos hε
  obtain ⟨δF,hδF,hvF⟩ := hv (ε/2) hHalf
  obtain ⟨δG,hδG,hgG⟩ := hg (ε/2) hHalf
  let s := min δF δG/2
  have hs : 0 < s := half_pos (lt_min hδF hδG)
  have hsF : |s| < δF := by
    rw [abs_of_pos hs]
    exact (half_lt_self (lt_min hδF hδG)).trans_le (min_le_left _ _)
  have hsG : |s| < δG := by
    rw [abs_of_pos hs]
    exact (half_lt_self (lt_min hδF hδG)).trans_le (min_le_right _ _)
  obtain ⟨hc,hconv,hsym,hi⟩ := hK s hs.ne'
  let H (x : E) := sSup ((fun z : E => inner ℝ z x) '' K s)
  have hHc : Continuous H := (compareShapeVariation_originalSupport_continuous_pos (K s) hc hconv hsym hi).1
  have hUnit (x : S) : ‖(x:E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hFRep (x : S) : F s (x:E) = s⁻¹*(H (x:E)-1) := by
    rw [show H (x:E) = 1+s*F s (x:E) from hSupport s hs.ne' (x:E) (hUnit x)]
    rw [add_sub_cancel_left, ←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  have hFc : Continuous (fun x : S => F s (x:E)) := by
    have heq : (fun x : S => F s (x:E)) = fun x : S => s⁻¹*(H (x:E)-1) := funext hFRep
    rw [heq]
    exact continuous_const.mul ((hHc.comp continuous_subtypeVal).sub continuous_const)
  have hEven (x : E) (hx : ‖x‖ = 1) : F s (-x) = F s x := by
    have hImage : (fun z : E => inner ℝ z (-x)) '' K s =
        (fun z : E => inner ℝ z x) '' K s := by
      ext t
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨-z,hsym z hz,by
          change inner ℝ (-z) x = inner ℝ z (-x)
          rw [inner_neg_left,inner_neg_right]⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨-z,hsym z hz,by
          change inner ℝ (-z) (-x) = inner ℝ z x
          rw [inner_neg_left,inner_neg_right,neg_neg]⟩
    have hEq : H (-x) = H x := congrArg sSup hImage
    have h1 : H (-x) = 1+s*F s (-x) := hSupport s hs.ne' (-x) (by rw [norm_neg,hx])
    have h2 : H x = 1+s*F s x := hSupport s hs.ne' x hx
    rw [h1,h2] at hEq
    exact mul_left_cancel₀ hs.ne' (add_left_cancel hEq)
  let g : C(S,E) := ⟨fun x => G s (x:E), continuousOn_iff_continuous_domRestrict.mp (hGc s hs.ne')⟩
  let x₀ : S := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    change ‖(EuclideanSpace.single (0 : Fin (d+1)) (1:ℝ))‖ = 1
    exact (PiLp.norm_single 2 (fun _ : Fin (d+1) => ℝ) 0 1).trans norm_one⟩
  obtain ⟨P,hPe,hP⟩ := compareShapeVariation_actualEvenC1PolynomialDensity (d+1)
    (Nat.zero_lt_succ d) x₀ (F s) g hFc hEven
    (fun x => htan s hs.ne' (x:E) (hUnit x))
    (fun x => hF s hs.ne' (x:E) (hUnit x)) (ε/2) hHalf
  refine ⟨P,hPe,fun x => ⟨?_,?_⟩⟩
  · have hclose := hvF s hs.ne' hsF (x:E) x.property
    calc
      _ = |(MvPolynomial.eval (x:E).ofLp P-F s (x:E))+(F s (x:E)-F₀ (x:E))| := by congr 1; ring
      _ ≤ |MvPolynomial.eval (x:E).ofLp P-F s (x:E)|+|F s (x:E)-F₀ (x:E)| := abs_add_le _ _
      _ < ε/2+ε/2 := add_lt_add (hP x).1 hclose
      _ = ε := by ring
  · have hclose := hgG s hs.ne' hsG (x:E) x.property
    calc
      _ = ‖(compareShapeVariation_polynomialTangentGradient (d+1) P (x:E)-G s (x:E))+
        (G s (x:E)-G₀ (x:E))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖compareShapeVariation_polynomialTangentGradient (d+1) P (x:E)-G s (x:E)‖+
        ‖G s (x:E)-G₀ (x:E)‖ := norm_add_le _ _
      _ < ε/2+ε/2 := add_lt_add (hP x).2 hclose
      _ = ε := by ring

end TuranConvex
