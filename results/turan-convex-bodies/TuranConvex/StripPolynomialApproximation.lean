module

public import TuranConvex.Interface
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized strips and regular polynomial approximation -/

public section

open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- A finite intersection of literal closed symmetric supporting strips. -/
def symmetricSupportStrips {d M : ℕ} (ell : Fin M → Ambient d →L[ℝ] ℝ) :
    Set (Ambient d) :=
  {w | ∀ i, |ell i w| ≤ 1}

/-- The manuscript's even polynomial, with the Euclidean quadratic regularizer. -/
noncomputable def symmetricStripPolynomial {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε : ℝ) (w : Ambient d) : ℝ :=
  (∑ i, (ell i w) ^ (2 * k)) + ε * ‖w‖ ^ 2

private theorem strip_zero_mem_interior {d : ℕ} (L : SymmetricBody d) :
    (0 : Ambient d) ∈ interior (L.1 : Set (Ambient d)) := by
  obtain ⟨x, hx⟩ := L.2.2
  have hn : -x ∈ interior (L.1 : Set (Ambient d)) := by
    apply interior_maximal
      (t := (fun z : Ambient d ↦ -z) ⁻¹' interior (L.1 : Set (Ambient d)))
    · intro z hz
      change -z ∈ interior (L.1 : Set (Ambient d)) at hz
      simpa using L.2.1 (-z) (interior_subset hz)
    · exact isOpen_interior.preimage continuous_neg
    · change - -x ∈ interior (L.1 : Set (Ambient d))
      simpa using hx
  simpa only [midpoint_self_neg] using L.1.convex.interior.midpoint_mem hx hn

private theorem strip_closedBall {d : ℕ} (L : SymmetricBody d) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (0 : Ambient d) ρ ⊆ (L.1 : Set (Ambient d)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (strip_zero_mem_interior L))
  exact ⟨r / 2, by positivity,
    (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hball⟩

private theorem strip_scale_mem_interior {d : ℕ} (L : SymmetricBody d)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) {y : Ambient d}
    (hy : y ∈ (L.1 : Set (Ambient d))) :
    t • y ∈ interior (L.1 : Set (Ambient d)) := by
  obtain ⟨ρ, hρ, hball⟩ := strip_closedBall L
  have hδ : 0 < 1 - t := sub_pos.mpr ht₁
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨(1 - t) * ρ, mul_pos hδ hρ, ?_⟩
  intro x hx
  let z := (1 - t)⁻¹ • (x - t • y)
  have hz : z ∈ Metric.closedBall (0 : Ambient d) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, show ‖z‖ =
        (1 - t)⁻¹ * ‖x - t • y‖ by
          dsimp [z]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]]
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hδ).mpr (by
      rw [← dist_eq_norm, mul_comm ρ]
      exact (Metric.mem_ball.mp hx).le)
  have hm := L.1.convex hy (hball hz) ht₀ hδ.le (show t + (1 - t) = 1 by ring)
  have he : t • y + (1 - t) • z = x := by
    dsimp [z]
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    abel
  rwa [he] at hm

private theorem strip_subset_interior_outer {d : ℕ} (L : SymmetricBody d)
    {η : ℝ} (hη : 0 < η) :
    (L.1 : Set (Ambient d)) ⊆ interior ((1 + η) • (L.1 : Set (Ambient d))) := by
  intro y hy
  have hc : 0 < 1 + η := by linarith
  rw [interior_smul₀ hc.ne']
  refine ⟨(1 + η)⁻¹ • y,
    strip_scale_mem_interior L (inv_nonneg.mpr hc.le)
      ((inv_lt_one₀ hc).mpr (by linarith)) hy, ?_⟩
  change (1 + η) • ((1 + η)⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

private theorem strip_normalized_separator {d : ℕ} (L : SymmetricBody d) {x : Ambient d}
    (hx : x ∉ (L.1 : Set (Ambient d))) :
    ∃ ell : Ambient d →L[ℝ] ℝ, IsGreatest (ell '' (L.1 : Set (Ambient d))) 1 ∧ 1 < ell x := by
  let S := (L.1 : Set (Ambient d))
  obtain ⟨f, c, hc, hcx⟩ := geometric_hahn_banach_closed_point L.1.convex L.1.isClosed hx
  have h0 : (0 : Ambient d) ∈ S := interior_subset (strip_zero_mem_interior L)
  have hc0 : 0 < c := by simpa using hc 0 h0
  have hfx : 0 < f x := hc0.trans hcx
  obtain ⟨y, hy, hymax⟩ := L.1.isCompact.exists_isMaxOn L.1.nonempty f.continuous.continuousOn
  have htop : ∀ z ∈ S, f z ≤ f y := fun _ hz ↦ hymax hz
  obtain ⟨ρ, hρ, hball⟩ := strip_closedBall L
  let t := ρ / (‖x‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have htx : t • x ∈ Metric.closedBall (0 : Ambient d) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < ‖x‖ + 1 by positivity)).mpr
    nlinarith
  have hfpos : 0 < f (t • x) := by simpa [map_smul] using mul_pos ht hfx
  have hym : 0 < f y := hfpos.trans_le (htop _ (hball htx))
  let ell : Ambient d →L[ℝ] ℝ := (f y)⁻¹ • f
  have he (z : Ambient d) : ell z = f z / f y := by
    change (f y)⁻¹ * f z = f z / f y
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨ell, ⟨⟨y, hy, ?_⟩, ?_⟩, ?_⟩
  · rw [he, div_self hym.ne']
  · rintro _ ⟨z,hz,rfl⟩
    rw [he, div_le_iff₀ hym, one_mul]
    exact htop z hz
  · rw [he, lt_div_iff₀ hym, one_mul]
    exact (hc y hy).trans hcx

private theorem strip_radial_exit_frontier {d : ℕ} {O : Set (Ambient d)} (hO : IsClosed O)
    (h0 : (0 : Ambient d) ∈ O) {x : Ambient d} (hx : x ∉ O) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t • x ∈ frontier O := by
  let C : Set ℝ := Set.Icc 0 1 ∩ (fun t : ℝ ↦ t • x) ⁻¹' O
  have hf : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
  have hC : IsCompact C := isCompact_Icc.inter_right (hO.preimage hf)
  have hC₀ : (0 : ℝ) ∈ C := by simpa [C] using h0
  obtain ⟨t, ht, hmax⟩ := hC.exists_isMaxOn ⟨0,hC₀⟩ continuous_id.continuousOn
  have htlt : t < 1 := by
    refine lt_of_le_of_ne ht.1.2 ?_
    intro he
    have htO : t • x ∈ O := ht.2
    rw [he, one_smul] at htO
    exact hx htO
  refine ⟨t, ht.1, ?_⟩
  rw [hO.frontier_eq]
  refine ⟨ht.2, ?_⟩
  intro h
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.preimage hf) t (show t ∈ (fun u : ℝ ↦ u • x) ⁻¹' interior O from h)
  let δ := min (r / 2) ((1 - t) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδt : δ ≤ (1 - t) / 2 := min_le_right _ _
  have hu : t + δ ∈ Metric.ball t r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    linarith
  have huO : (t + δ) • x ∈ O := interior_subset (hb hu)
  have huC : t + δ ∈ C := ⟨⟨by linarith [ht.1.1], by linarith⟩, huO⟩
  have hh : t + δ ≤ t := hmax huC
  linarith

/-- Every strip comes from an actually attained support maximum on L.
The finite intersection also avoids the whole outer frontier. -/
theorem exists_symmetric_strip_sandwich {d : ℕ} (hd : 2 ≤ d) (L : SymmetricBody d)
    (η : ℝ) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ (M : ℕ) (ell : Fin M → Ambient d →L[ℝ] ℝ),
      (∀ i, IsGreatest ((ell i) '' (L.1 : Set (Ambient d))) 1) ∧
      (L.1 : Set (Ambient d)) ⊆ symmetricSupportStrips ell ∧
      symmetricSupportStrips ell ⊆ (1 + η) • (L.1 : Set (Ambient d)) ∧
      Disjoint (symmetricSupportStrips ell)
        (frontier ((1 + η) • (L.1 : Set (Ambient d)))) := by
  classical
  -- The source only needs the d ≥ 2, η < 1 range; the strip argument is wider.
  have _sourceRange : 2 ≤ d ∧ η < 1 := ⟨hd, hη₁⟩
  let S := (L.1 : Set (Ambient d))
  let O := (1 + η) • S
  have hO : IsCompact O := L.1.isCompact.smul (1 + η)
  have hS : S ⊆ interior O := strip_subset_interior_outer L hη
  have hF : IsCompact (frontier O) := hO.of_isClosed_subset isClosed_frontier (by
    rw [hO.isClosed.frontier_eq]
    exact Set.sdiff_subset)
  have hno : ∀ w : Ambient d, w ∈ frontier O → w ∉ interior O := by
    rw [hO.isClosed.frontier_eq]
    exact fun _ h ↦ h.2
  have hs : ∀ x : frontier O, ∃ ell : Ambient d →L[ℝ] ℝ,
      IsGreatest (ell '' S) 1 ∧ 1 < ell x := by
    intro x
    apply strip_normalized_separator L
    intro hx
    exact hno x x.2 (hS hx)
  choose ell hmax hcut using hs
  let U (x : frontier O) : Set (Ambient d) := {z | 1 < ell x z}
  obtain ⟨T, hcover⟩ := hF.elim_finite_subcover U
    (fun x ↦ isOpen_lt continuous_const (ell x).continuous) (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hcut ⟨x,hx⟩⟩)
  let e : Fin T.card ≃ ↥T := (T.equivFinOfCardEq rfl).symm
  let Ls (i : Fin T.card) : Ambient d →L[ℝ] ℝ := ell (e i).1
  have hinc : S ⊆ symmetricSupportStrips Ls := by
    intro x hx i
    have h₁ : Ls i x ≤ 1 := (hmax (e i).1).2 ⟨x,hx,rfl⟩
    have h₂ : Ls i (-x) ≤ 1 := (hmax (e i).1).2 ⟨-x,L.2.1 x hx,rfl⟩
    rw [map_neg] at h₂
    exact (abs_le.mpr ⟨by linarith, h₁⟩)
  have hdj : Disjoint (symmetricSupportStrips Ls) (frontier O) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxf
    obtain ⟨z,hz,hzx⟩ := Set.mem_iUnion₂.mp (hcover hxf)
    let i : Fin T.card := e.symm ⟨z,hz⟩
    have hii : Ls i x = ell z x := by simp [Ls, i]
    have hlt : 1 < ell z x := hzx
    exact (not_lt_of_ge ((le_abs_self _).trans (hx i))) (by rwa [hii])
  refine ⟨T.card, Ls, fun i ↦ hmax (e i).1, hinc, ?_, hdj⟩
  intro x hx
  by_contra hout
  have h0 : (0 : Ambient d) ∈ O :=
    interior_subset (hS (interior_subset (strip_zero_mem_interior L)))
  obtain ⟨t, ht, htf⟩ := strip_radial_exit_frontier hO.isClosed h0 hout
  have htL : t • x ∈ symmetricSupportStrips Ls := by
    intro i
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    calc
      t * |Ls i x| ≤ 1 * |Ls i x| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using hx i
  exact Set.disjoint_left.mp hdj htL htf

/-- The inherited Hausdorff metric is controlled by a radial inclusion sandwich
and a literal Euclidean radius bound. -/
theorem symmetricBody_dist_le_of_radial_sandwich {d : ℕ} (L K : SymmetricBody d)
    {η R : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hrad : ∀ w ∈ (L.1 : Set (Ambient d)), ‖w‖ ≤ R)
    (hin : (1 - η) • (L.1 : Set (Ambient d)) ⊆ (K.1 : Set (Ambient d)))
    (hout : (K.1 : Set (Ambient d)) ⊆ (1 + η) • (L.1 : Set (Ambient d))) :
    dist K L ≤ η * R := by
  change Metric.hausdorffDist (K.1 : Set (Ambient d)) (L.1 : Set (Ambient d)) ≤ η * R
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hη hR)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hout hx
    refine ⟨y, hy, ?_⟩
    have hsub : (1 + η) • y - y = η • y := by
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hrad y hy) hη
  · intro y hy
    refine ⟨(1 - η) • y, hin ⟨y, hy, rfl⟩, ?_⟩
    have hsub : y - (1 - η) • y = η • y := by
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hrad y hy) hη

/-- Smoothness, strong convexity with the genuine Euclidean modulus, evenness,
and the quadratic lower bound for the literal polynomial. -/
theorem symmetricStripPolynomial_properties {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (symmetricStripPolynomial ell k ε) ∧
      StrongConvexOn Set.univ (2 * ε) (symmetricStripPolynomial ell k ε) ∧
      symmetricStripPolynomial ell k ε 0 = 0 ∧
      (∀ w, symmetricStripPolynomial ell k ε (-w) = symmetricStripPolynomial ell k ε w) ∧
      (∀ w, ε * ‖w‖ ^ 2 ≤ symmetricStripPolynomial ell k ε w) := by
  -- The formula proves this modulus even without assuming it is positive.
  have _sourceRegularizer : 0 < ε := hε
  have he : Even (2 * k) := ⟨k, by omega⟩
  have hp (i : Fin M) : ContDiff ℝ ∞ (fun w : Ambient d ↦ (ell i w) ^ (2*k)) :=
    (ell i).contDiff.pow _
  have hC : ContDiff ℝ ∞ (symmetricStripPolynomial ell k ε) := by
    unfold symmetricStripPolynomial
    exact (ContDiff.sum (fun i _ ↦ hp i)).add
      (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hconv (i : Fin M) : ConvexOn ℝ Set.univ
      (fun w : Ambient d ↦ (ell i w) ^ (2*k)) := by
    have hscalar := (he.strictConvexOn_pow (by omega : 2*k ≠ 0)).convexOn
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    change (ell i (a • x + b • y))^(2*k) ≤ a * (ell i x)^(2*k) + b * (ell i y)^(2*k)
    rw [map_add, map_smul, map_smul]
    exact hscalar.2 (Set.mem_univ (ell i x)) (Set.mem_univ (ell i y)) ha hb hab
  have hsum : ConvexOn ℝ Set.univ (fun w : Ambient d ↦ ∑ i, (ell i w) ^ (2*k)) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hconv i).2 hx hy ha hb hab
  have hstrong : StrongConvexOn Set.univ (2*ε) (symmetricStripPolynomial ell k ε) := by
    apply strongConvexOn_iff_convex.mpr
    have heq : (fun w : Ambient d ↦ symmetricStripPolynomial ell k ε w -
        (2*ε)/2 * ‖w‖^2) = (fun w : Ambient d ↦ ∑ i, (ell i w) ^ (2*k)) := by
      funext w
      unfold symmetricStripPolynomial
      ring
    rw [heq]
    exact hsum
  refine ⟨hC, hstrong, ?_, ?_, ?_⟩
  · simp [symmetricStripPolynomial, show 2*k ≠ 0 by omega]
  · intro w
    simp only [symmetricStripPolynomial, map_neg, he.neg_pow, norm_neg]
  · intro w
    unfold symmetricStripPolynomial
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ he.pow_nonneg _)

private theorem strip_line_norm_sq {d : ℕ} (w q : Ambient d) (t : ℝ) :
    ‖w + t • q‖ ^ 2 = ‖w‖^2 + 2 * (inner ℝ w q) * t + ‖q‖^2 * t^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem strip_affine_deriv (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a+b*s) b t := by
  exact (hasDerivAt_const_mul (x := t) b).const_add a

private theorem strip_line_eval_deriv {d M : ℕ} (ell : Fin M → Ambient d →L[ℝ] ℝ)
    (i : Fin M) (w q : Ambient d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ell i (w + s • q)) (ell i q) t := by
  have he : (fun s : ℝ ↦ ell i (w+s • q)) = (fun s ↦ ell i w+ell i q*s) := by
    funext s
    simp only [map_add, map_smul, smul_eq_mul, mul_comm s]
  rw [he]
  exact strip_affine_deriv _ _ _

private theorem strip_line_norm_sq_derivative {d : ℕ} (w q : Ambient d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖w + s • q‖^2)
      (2 * (inner ℝ w q) + 2 * ‖q‖^2 * t) t := by
  simp_rw [strip_line_norm_sq]
  have hlin := strip_affine_deriv (‖w‖^2) (2 * (inner ℝ w q)) t
  have hquad := ((hasDerivAt_id' t).fun_pow 2).const_mul (‖q‖^2)
  convert hlin.add hquad using 1
  simp
  ring

private theorem strip_poly_line_first {d M : ℕ} (ell : Fin M → Ambient d →L[ℝ] ℝ)
    (k : ℕ) (ε : ℝ) (w q : Ambient d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ symmetricStripPolynomial ell k ε (w+s • q))
      ((∑ i, ((2*k : ℕ) : ℝ) * (ell i (w+t • q))^(2*k-1) * ell i q) +
        ε*(2*(inner ℝ w q) + 2*‖q‖^2*t)) t := by
  unfold symmetricStripPolynomial
  exact (HasDerivAt.fun_sum (fun i _ ↦ (strip_line_eval_deriv ell i w q t).fun_pow (2*k))).add
    ((strip_line_norm_sq_derivative w q t).const_mul ε)

/-- The exact first derivative in the radial direction. In particular it is
positive at every point of the unit level. -/
theorem symmetricStripPolynomial_radial_derivative {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) (w : Ambient d) :
    let Φ := symmetricStripPolynomial ell k ε
    (fderiv ℝ Φ w) w =
        (∑ i, ((2 * k : ℕ) : ℝ) * (ell i w) ^ (2 * k)) + 2 * ε * ‖w‖ ^ 2 ∧
      (Φ w = 1 → 0 < (fderiv ℝ Φ w) w) := by
  let Φ := symmetricStripPolynomial ell k ε
  change (fderiv ℝ Φ w) w =
    (∑ i, ((2*k : ℕ) : ℝ) * (ell i w)^(2*k)) + 2*ε*‖w‖^2 ∧
    (Φ w = 1 → 0 < (fderiv ℝ Φ w) w)
  obtain ⟨hC, _, hzero, _, _⟩ := symmetricStripPolynomial_properties ell k hk ε hε
  have hPhi0 : Φ 0 = 0 := hzero
  have hdiff : DifferentiableAt ℝ Φ w := hC.differentiable (by simp) w
  have hlinear : HasDerivAt (fun t : ℝ ↦ w+t • w) w 0 := by
    simpa only [Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) w).add ((hasDerivAt_id' (0:ℝ)).smul_const w)
  have hfirst : HasDerivAt (fun t : ℝ ↦ Φ (w+t • w)) ((fderiv ℝ Φ w) w) 0 := by
    have h₁ := hdiff.hasFDerivAt
    have hbase : w = w+(0:ℝ) • w := by simp
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) h₁ hlinear hbase
  have hcal := strip_poly_line_first ell k ε w w 0
  have hp (i : Fin M) : (ell i w)^(2*k-1) * ell i w = (ell i w)^(2*k) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]
  have hr : (fderiv ℝ Φ w) w =
      (∑ i, ((2*k : ℕ) : ℝ) * (ell i w)^(2*k)) + 2*ε*‖w‖^2 := by
    rw [← hfirst.deriv, hcal.deriv]
    simp only [zero_smul, add_zero, mul_zero, real_inner_self_eq_norm_sq]
    simp only [mul_assoc, hp]
    ring
  refine ⟨hr, ?_⟩
  intro hw
  have hn : w ≠ 0 := by
    intro h
    rw [h, hPhi0] at hw
    norm_num at hw
  have he : Even (2*k) := ⟨k, by omega⟩
  have hs : 0 ≤ ∑ i, ((2*k : ℕ) : ℝ) * (ell i w)^(2*k) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (he.pow_nonneg _)
  rw [hr]
  exact add_pos_of_nonneg_of_pos hs (by positivity)

/-- The actual second derivative along a line is bounded below by the
quadratic part. This is not a curvature statement about arbitrary sets. -/
theorem symmetricStripPolynomial_second_directional_derivative {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) (w q : Ambient d) :
    let D₂ := iteratedDeriv 2 (fun t : ℝ ↦ symmetricStripPolynomial ell k ε (w + t • q)) 0
    D₂ =
      (∑ i, ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) *
        (ell i w) ^ (2 * k - 2) * (ell i q) ^ 2) + 2 * ε * ‖q‖ ^ 2 ∧
      2 * ε * ‖q‖ ^ 2 ≤ D₂ := by
  have _sourceRegularizer : 0 < ε := hε
  change iteratedDeriv 2 (fun t : ℝ ↦ symmetricStripPolynomial ell k ε (w+t • q)) 0 =
      (∑ i, ((2*k : ℕ) : ℝ) * ((2*k-1 : ℕ) : ℝ) *
        (ell i w)^(2*k-2) * (ell i q)^2) + 2*ε*‖q‖^2 ∧
    2*ε*‖q‖^2 ≤ iteratedDeriv 2 (fun t : ℝ ↦ symmetricStripPolynomial ell k ε (w+t • q)) 0
  let G (t : ℝ) := (∑ i, ((2*k : ℕ) : ℝ) * (ell i (w+t • q))^(2*k-1) * ell i q) +
    ε*(2*(inner ℝ w q) + 2*‖q‖^2*t)
  have hG : deriv (fun t : ℝ ↦ symmetricStripPolynomial ell k ε (w+t • q)) = G := by
    funext t
    exact (strip_poly_line_first ell k ε w q t).deriv
  have hd (i : Fin M) : HasDerivAt
      (fun t : ℝ ↦ ((2*k : ℕ) : ℝ) * (ell i (w+t • q))^(2*k-1) * ell i q)
      (((2*k : ℕ) : ℝ) * ((2*k-1 : ℕ) : ℝ) * (ell i w)^(2*k-2) * (ell i q)^2) 0 := by
    have h := (((strip_line_eval_deriv ell i w q 0).fun_pow (2*k-1)).const_mul
      ((2*k : ℕ) : ℝ)).mul_const (ell i q)
    convert h using 1
    simp only [zero_smul, add_zero, show 2*k-1-1 = 2*k-2 by omega]
    ring
  have hq := (strip_affine_deriv (2*(inner ℝ w q)) (2*‖q‖^2) 0).const_mul ε
  have hdG : HasDerivAt G
      ((∑ i, ((2*k : ℕ) : ℝ) * ((2*k-1 : ℕ) : ℝ) *
        (ell i w)^(2*k-2) * (ell i q)^2) + 2*ε*‖q‖^2) 0 := by
    convert (HasDerivAt.fun_sum (fun i _ ↦ hd i)).add hq using 1
    ring
  rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hG, hdG.deriv]
  refine ⟨rfl, ?_⟩
  have he : Even (2*k-2) := ⟨k-1, by omega⟩
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (by positivity) (he.pow_nonneg _)) (sq_nonneg _))

/-- The actual regular polynomial body, with a uniform strict margin on the
inner compact copy and explicit Hausdorff control in the original ambient. -/
theorem exists_symmetric_strip_polynomial_approximation {d : ℕ}
    (hd : 2 ≤ d) (L : SymmetricBody d) (η : ℝ) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ (M : ℕ) (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε μ : ℝ)
      (K : SymmetricBody d),
      let Φ := symmetricStripPolynomial ell k ε
      0 < k ∧ 0 < ε ∧ 0 < μ ∧
      (∀ i, IsGreatest ((ell i) '' (L.1 : Set (Ambient d))) 1) ∧
      (∀ w ∈ (1 - η) • (L.1 : Set (Ambient d)), Φ w ≤ 1 - μ) ∧
      (K.1 : Set (Ambient d)) = {w | Φ w ≤ 1} ∧
      (1 - η) • (L.1 : Set (Ambient d)) ⊆ {w | Φ w < 1} ∧
      {w | Φ w < 1} ⊆ (K.1 : Set (Ambient d)) ∧
      (K.1 : Set (Ambient d)) ⊆ (1 + η) • (L.1 : Set (Ambient d)) ∧
      interior (K.1 : Set (Ambient d)) = {w | Φ w < 1} ∧
      frontier (K.1 : Set (Ambient d)) = {w | Φ w = 1} ∧
      StrictConvex ℝ (K.1 : Set (Ambient d)) ∧
      (∀ R : ℝ, 0 ≤ R →
        (∀ w ∈ (L.1 : Set (Ambient d)), ‖w‖ ≤ R) → dist K L ≤ η * R) := by
  obtain ⟨M, ell, hmax, hstrip, hout, _⟩ := exists_symmetric_strip_sandwich hd L η hη hη₁
  let S := (L.1 : Set (Ambient d))
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Ambient d)).mp L.1.isCompact.isBounded
  let R := max (1 : ℝ) r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hrad : ∀ w ∈ S, ‖w‖ ≤ R := by
    intro w hw
    have hw' := Metric.mem_closedBall.mp (hr hw)
    rw [dist_zero_right] at hw'
    exact hw'.trans (le_max_right _ _)
  let ε := 1 / (4 * R^2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε * R^2 = 1/4 := by dsimp [ε]; field_simp [hR.ne']
  let b := 1 - η
  have hb₀ : 0 < b := sub_pos.mpr hη₁
  have hb₁ : b < 1 := by dsimp [b]; linarith
  let q : ℝ := 1 / (4 * ((M : ℝ) + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hqM : (M : ℝ)*q ≤ 1/4 := by
    dsimp [q]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))).mpr
    linarith
  have hq₁ : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((M : ℝ) + 1))).mpr
    have hM : (0 : ℝ) ≤ M := by positivity
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (b^2)^k < q :=
    exists_pow_lt_of_lt_one hq (by simpa using (sq_lt_sq₀ hb₀.le zero_le_one).mpr hb₁)
  have hk₀ : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, pow_zero] at hk
    exact (not_lt_of_ge hq₁) hk
  let Φ := symmetricStripPolynomial ell k ε
  have heven : Even (2*k) := ⟨k, by omega⟩
  obtain ⟨hC, hSC, hzero, hneg, hlo⟩ := symmetricStripPolynomial_properties ell k hk₀ ε hε
  have hPhi0 : Φ 0 = 0 := hzero
  have hPhiNeg (w) : Φ (-w) = Φ w := hneg w
  have hstrict : StrictConvexOn ℝ Set.univ Φ := hSC.strictConvexOn (by positivity)
  have hmargin : ∀ w ∈ b • S, Φ w ≤ 1 - (1/2 : ℝ) := by
    rintro _ ⟨w, hw, rfl⟩
    have hN : ‖b • w‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb₁.le).trans (hrad w hw)
    have hPN (i : Fin M) : (ell i (b • w))^(2*k) ≤ q := by
      have hi : |ell i w| ≤ 1 := hstrip hw i
      calc
        (ell i (b • w))^(2*k) = |ell i (b • w)|^(2*k) := (heven.pow_abs _).symm
        _ ≤ b^(2*k) := by
          apply pow_le_pow_left₀ (abs_nonneg _)
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hb₀]
          simpa using mul_le_mul_of_nonneg_left hi hb₀.le
        _ ≤ q := by simpa only [pow_mul] using hk.le
    have hsum : (∑ i, (ell i (b • w))^(2*k)) ≤ 1/4 := by
      calc
        _ ≤ ∑ _i : Fin M, q := Finset.sum_le_sum fun i _ ↦ hPN i
        _ = (M : ℝ)*q := by simp [nsmul_eq_mul]
        _ ≤ _ := hqM
    have hquad : ε * ‖b • w‖^2 ≤ 1/4 := by
      rw [← hεR]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN 2) hε.le
    change (∑ i, (ell i (b • w))^(2*k)) + ε * ‖b • w‖^2 ≤ 1 - (1/2 : ℝ)
    linarith
  let Q : Set (Ambient d) := {w | Φ w ≤ 1}
  let U : Set (Ambient d) := {w | Φ w < 1}
  have hclosed : IsClosed Q := isClosed_le hC.continuous continuous_const
  have hopen : IsOpen U := isOpen_lt hC.continuous continuous_const
  have hUQ : U ⊆ Q := by
    intro x hx
    change Φ x < 1 at hx
    exact hx.le
  have hinner : b • S ⊆ U := fun _ hw ↦ by
    change Φ _ < 1
    linarith [hmargin _ hw]
  have hQout : Q ⊆ (1+η) • S := by
    intro w hw
    apply hout
    intro i
    have hn : ∀ j : Fin M, 0 ≤ (ell j w)^(2*k) := fun j ↦ heven.pow_nonneg _
    have hsingle : (ell i w)^(2*k) ≤ ∑ j, (ell j w)^(2*k) :=
      Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)
    have hsum : (∑ j, (ell j w)^(2*k)) ≤ Φ w :=
      le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _))
    have hp : (ell i w)^(2*k) ≤ 1 := (hsingle.trans hsum).trans hw
    apply le_of_pow_le_pow_left₀ (show 2*k ≠ 0 by omega) (show (0:ℝ) ≤ 1 by norm_num)
    rw [heven.pow_abs, one_pow]
    exact hp
  have hinter : interior Q = U := by
    apply Set.Subset.antisymm ?_ (interior_maximal hUQ hopen)
    intro x hx
    have hxQ : Φ x ≤ 1 := interior_subset hx
    change Φ x < 1
    by_contra h
    have hx₁ : Φ x = 1 := le_antisymm hxQ (le_of_not_gt h)
    have hx0 : x ≠ 0 := by
      intro he
      rw [he, hPhi0] at hx₁
      norm_num at hx₁
    obtain ⟨r', hr', hxb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let t := r'/(2*‖x‖)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have ht : 0 < t := by dsimp [t]; positivity
    have hsmall : ‖t • x‖ < r' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity : 0 < 2*‖x‖)).mpr (by nlinarith [mul_pos hr' hnx])
    let u := x + t • x
    let v := x - t • x
    have hu : u ∈ Q := hxb (by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [u] using hsmall)
    have hv : v ∈ Q := hxb (by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [v, sub_eq_add_neg] using hsmall)
    have huv : u ≠ v := by
      intro hh
      have h2 : (2*t) • x = u - v := by
        dsimp [u,v]
        module
      exact (smul_ne_zero (by positivity : 2*t ≠ 0) hx0) (h2.trans (sub_eq_zero.mpr hh))
    have hmid : ((1/2:ℝ) • u + (1/2:ℝ) • v) = x := by
      dsimp [u,v]
      module
    have hlt := hstrict.lt_on_open_segment' (Set.mem_univ u) (Set.mem_univ v) huv
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
      (show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num)
    rw [hmid] at hlt
    exact h (hlt.trans_le (max_le hu hv))
  have hfront : frontier Q = {w | Φ w = 1} := by
    rw [hclosed.frontier_eq, hinter]
    ext w
    change (Φ w ≤ 1 ∧ ¬ Φ w < 1) ↔ Φ w = 1
    exact ⟨fun h ↦ le_antisymm h.1 (le_of_not_gt h.2), fun h ↦ by simp [h]⟩
  have hstrictQ : StrictConvex ℝ Q := by
    intro x hx y hy hxy a c ha hc hac
    rw [hinter]
    exact (hstrict.lt_on_open_segment' (Set.mem_univ x) (Set.mem_univ y) hxy ha hc hac).trans_le
      (max_le hx hy)
  have hcQ : Convex ℝ Q := hstrictQ.convex
  have hkQ : IsCompact Q := (L.1.isCompact.smul (1+η)).of_isClosed_subset hclosed hQout
  have hzeroU : (0 : Ambient d) ∈ U := by change Φ 0 < 1; rw [hPhi0]; norm_num
  let K : SymmetricBody d :=
    ⟨⟨Q, hcQ, hkQ, ⟨0,hUQ hzeroU⟩⟩,
      (fun w hw ↦ by change Φ (-w) ≤ 1; rw [hPhiNeg]; exact hw),
      ⟨0, by change (0 : Ambient d) ∈ interior Q; rw [hinter]; exact hzeroU⟩⟩
  refine ⟨M,ell,k,ε,1/2,K,hk₀,hε,by norm_num,hmax,hmargin,rfl,hinner,hUQ,hQout,
    hinter,hfront,hstrictQ,?_⟩
  intro r' hr' hb'
  exact symmetricBody_dist_le_of_radial_sandwich L K hη.le hr' hb'
    (hinner.trans hUQ) hQout

end TuranConvex
