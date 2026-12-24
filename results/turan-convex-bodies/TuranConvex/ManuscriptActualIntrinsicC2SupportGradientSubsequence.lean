module
public import TuranConvex.ManuscriptActualIntrinsicC2FieldsUniformChordal
public import TuranConvex.ManuscriptUniformLipschitzFieldsSubsequence
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Positivity

open Metric Set Filter
open scoped Topology
namespace TuranConvex

/-- A simultaneous C¹-type subsequence of the actual normalized
support and tangent-gradient fields when the intrinsic C² bounds
are uniform. The derivative/hessian assumptions refer to actual
sphere charts, not an assumed C¹-convergent sequence. -/
public theorem manuscript_actual_intrinsic_C2_support_gradient_subsequence
    {d : ℕ}
    (F : ℕ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (B₀ B₁ H : ℝ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hH : 0 ≤ H) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    (∀ n x, ‖x‖ = 1 → |F n x| ≤ B₀) →
    (∀ n x, ‖x‖ = 1 → ‖G n x‖ ≤ B₁) →
    (∀ n x, ‖x‖ = 1 → inner ℝ (G n x) x = 0) →
    (∀ n x, ‖x‖ = 1 → HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F n ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x))
      ((innerSL ℝ (G n x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    (∀ n x, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G n ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ H*‖z‖) →
    ∃ F₀ : C(S,ℝ), ∃ G₀ : C(S,E), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : S,
        |F (φ n) (x:E)-F₀ x| < ε ∧ ‖G (φ n) (x:E)-G₀ x‖ < ε := by
  intro E S hFval hGval htan hF hHess
  let L := max (max (2*B₀) (2*B₁)) (max (2*B₁) (2*(B₁+H)))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hNorm (x : S) : ‖(x:E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hLip (n : ℕ) (x y : S) :
      dist (F n (x:E)) (F n (y:E)) ≤ L*dist x y ∧
      dist (G n (x:E)) (G n (y:E)) ≤ L*dist x y := by
    have hh := (manuscript_actual_intrinsic_C2_fields_uniform_chordal
      (F n) (G n) B₀ B₁ H hB₀ hB₁ hH (hFval n) (hGval n)
      (htan n) (hF n) (hHess n)).2 (y:E) (x:E) (hNorm y) (hNorm x)
    change dist (F n (x:E)) (F n (y:E)) ≤ L*dist (x:E) (y:E) ∧
      dist (G n (x:E)) (G n (y:E)) ≤ L*dist (x:E) (y:E)
    rw [Real.dist_eq,dist_eq_norm (G n (x:E)) _,dist_eq_norm (x:E) _]
    exact hh
  have hFc (n : ℕ) : Continuous (fun x : S => F n (x:E)) := by
    have hh : LipschitzWith (Real.toNNReal L) (fun x : S => F n (x:E)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.coe_toNNReal _ hL]
      exact (hLip n x y).1
    exact hh.continuous
  have hGc (n : ℕ) : Continuous (fun x : S => G n (x:E)) := by
    have hh : LipschitzWith (Real.toNNReal L) (fun x : S => G n (x:E)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.coe_toNNReal _ hL]
      exact (hLip n x y).2
    exact hh.continuous
  let J (n : ℕ) : C(S,ℝ×E) := ⟨fun x => (F n (x:E),G n (x:E)), (hFc n).prodMk (hGc n)⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hJBound (n : ℕ) (x : S) : ‖J n x‖ ≤ max B₀ B₁ := by
    change ‖(F n (x:E),G n (x:E))‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_le ( (hFval n (x:E) (hNorm x)).trans (le_max_left _ _))
      ((hGval n (x:E) (hNorm x)).trans (le_max_right _ _))
  have hJLip (n : ℕ) (x y : S) : dist (J n x) (J n y) ≤ L*dist x y := by
    change dist (F n (x:E),G n (x:E)) (F n (y:E),G n (y:E)) ≤ _
    rw [Prod.dist_eq]
    exact max_le (hLip n x y).1 (hLip n x y).2
  obtain ⟨Z,φ,hφ,hZ⟩ := manuscript_uniform_lipschitz_fields_subsequence
    J (max B₀ B₁) L hL hJBound hJLip
  let F₀ : C(S,ℝ) := ⟨fun x => (Z x).1,continuous_fst.comp Z.continuous⟩
  let G₀ : C(S,E) := ⟨fun x => (Z x).2,continuous_snd.comp Z.continuous⟩
  refine ⟨F₀,G₀,φ,hφ,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hZ ε hε
  refine ⟨N,?_⟩
  intro n hn x
  have hd := hN n hn
  change dist (J (φ n)) Z < ε at hd
  rw [dist_eq_norm] at hd
  have hpoint := (ContinuousMap.norm_coe_le_norm (J (φ n)-Z) x).trans_lt hd
  change ‖(F (φ n) (x:E)-F₀ x,G (φ n) (x:E)-G₀ x)‖ < ε at hpoint
  rw [Prod.norm_def,Real.norm_eq_abs] at hpoint
  exact ⟨(le_max_left _ _).trans_lt hpoint,(le_max_right _ _).trans_lt hpoint⟩

end TuranConvex
