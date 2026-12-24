module

public import TuranConvex.StripPolynomialApproximation
import all TuranConvex.StripPolynomialApproximation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

/-! # Section 5: the actual fixed-strength crease and its six vertical endpoints -/

public section

open Filter

open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- The actual coordinate in the orthonormal frame, in the original ambient. -/
noncomputable def creaseCoordinate {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (j : Fin d) (w : Ambient d) : ℝ :=
  inner ℝ (b j) w

/-- The full manuscript creasing expression, with no vertical term. -/
noncomputable def creaseLevel {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (κ a : ℝ) (w : Ambient d) : ℝ :=
  Φ w + κ * ((∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j w|) +
    max (|creaseCoordinate b h w| - a) 0)

/-- The axis section is first, the positive shoulder is second. -/
noncomputable def creaseTipOffset (a : ℝ) (i : Fin 3) : ℝ :=
  ![0, a, -a] i

/-- Antipodal reflection exchanges the two shoulder sections. -/
def creaseOppositeSection (i : Fin 3) : Fin 3 :=
  ![0, 2, 1] i

/-- A point at height z on one of the three literal vertical lines. -/
noncomputable def creaseSectionPoint {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (a : ℝ) (i : Fin 3) (z : ℝ) : Ambient d :=
  creaseTipOffset a i • b h + z • b v

/-- A predicate about the displayed sublevel and its actual points. The
inequalities refer to the derivative of the polynomial, not to a purported
ambient derivative of the creased defining function. -/
structure CreasedSixTipSections {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (κ a : ℝ) (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ) : Prop where
  horizontal_ne : h ≠ v
  strength_pos : 0 < κ
  offset_pos : 0 < a
  carrier_eq : (K.1 : Set (Ambient d)) = {w | creaseLevel Φ b v h κ a w ≤ 1}
  strict_convex : StrictConvex ℝ (K.1 : Set (Ambient d))
  upper_positive : ∀ i, 0 < zUpper i
  lower_negative : ∀ i, zLower i < 0
  section_mem : ∀ i z, creaseSectionPoint b v h a i z ∈ (K.1 : Set (Ambient d)) ↔
    z ∈ Set.Icc (zLower i) (zUpper i)
  section_level : ∀ i z, creaseLevel Φ b v h κ a (creaseSectionPoint b v h a i z) = 1 ↔
    z = zLower i ∨ z = zUpper i
  reflected_height : ∀ i, zLower i = -zUpper (creaseOppositeSection i)
  lower_frontier : ∀ i, creaseSectionPoint b v h a i (zLower i) ∈ frontier (K.1 : Set (Ambient d))
  upper_frontier : ∀ i, creaseSectionPoint b v h a i (zUpper i) ∈ frontier (K.1 : Set (Ambient d))
  upper_vertical : ∀ i, 0 < (fderiv ℝ Φ (creaseSectionPoint b v h a i (zUpper i))) (b v)
  lower_vertical : ∀ i, (fderiv ℝ Φ (creaseSectionPoint b v h a i (zLower i))) (b v) < 0
  horizontal_small : ∀ i j, j ≠ v →
    |(fderiv ℝ Φ (creaseSectionPoint b v h a i (zLower i))) (b j)| < κ / 2 ∧
    |(fderiv ℝ Φ (creaseSectionPoint b v h a i (zUpper i))) (b j)| < κ / 2
  upper_separated : ∀ i j, i ≠ j →
    let pi := creaseSectionPoint b v h a i (zUpper i)
    let pj := creaseSectionPoint b v h a j (zUpper j)
    pi ≠ pj ∧ pi ≠ -pj
  mixed_interior : ∀ i j, i ≠ j →
    let pi := creaseSectionPoint b v h a i (zUpper i)
    let pj := creaseSectionPoint b v h a j (zUpper j)
    pi + pj ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient d))) ∧
    pi - pj ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient d)))
  close_pair : creaseSectionPoint b v h a 0 (zUpper 0) -
    creaseSectionPoint b v h a 1 (zUpper 1) ∈ interior (K.1 : Set (Ambient d))

private theorem creaseB_inball {d : ℕ} (S : SymmetricBody d) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : Ambient d) r ⊆ (S.1 : Set (Ambient d)) := by
  obtain ⟨x, hx⟩ := S.2.2
  have hneg : -x ∈ interior (S.1 : Set (Ambient d)) := by
    apply interior_maximal
      (t := (fun w : Ambient d ↦ -w) ⁻¹' interior (S.1 : Set (Ambient d)))
    · intro w hw
      change -w ∈ interior (S.1 : Set (Ambient d)) at hw
      simpa using S.2.1 (-w) (interior_subset hw)
    · exact isOpen_interior.preimage continuous_neg
    · change - -x ∈ interior (S.1 : Set (Ambient d))
      simpa using hx
  have h0 : (0 : Ambient d) ∈ interior (S.1 : Set (Ambient d)) := by
    simpa only [midpoint_self_neg] using S.1.convex.interior.midpoint_mem hx hneg
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  exact ⟨r/2, by positivity, (Metric.closedBall_subset_ball (show r/2<r by linarith)).trans hb⟩

private theorem creaseB_right_decrease {f : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f c x) (hc : c < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x+t) < f x := by
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (f (x+t)-f x) < 0 := by
    simpa only [smul_eq_mul] using hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hc)
  filter_upwards [hneg, (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t)] with t h ht
  exact sub_neg.mp (neg_of_mul_neg_right h (inv_nonneg.mpr ht.le))

private theorem creaseB_line_hasDeriv {d : ℕ} {Φ : Ambient d → ℝ}
    {p : Ambient d} (hp : DifferentiableAt ℝ Φ p) (q : Ambient d) :
    HasDerivAt (fun s : ℝ ↦ Φ (p+s • q)) ((fderiv ℝ Φ p) q) 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ p+s • q) q 0 := by
    simpa only [Pi.add_def,zero_add,one_smul] using
      (hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id' (0:ℝ)).smul_const q)
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hp.hasFDerivAt hlin (by simp)

/-- At a maximum-norm point of the real polynomial body, take its actual unit
direction as the vertical frame vector. No other tip is asserted stationary. -/
theorem symmetricStripPolynomial_exists_max_radius_frame {d M : ℕ} (hd : 2 ≤ d)
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (S : SymmetricBody d)
    (hS : (S.1 : Set (Ambient d)) = {w | symmetricStripPolynomial ell k ε w ≤ 1}) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (b₀ : ℝ),
      let Φ := symmetricStripPolynomial ell k ε
      h ≠ v ∧ 0 < b₀ ∧ ‖b v‖ = 1 ∧
      Φ (b₀ • b v) = 1 ∧
      (∀ w ∈ (S.1 : Set (Ambient d)), ‖w‖ ≤ b₀) ∧
      0 < (fderiv ℝ Φ (b₀ • b v)) (b v) ∧
      (∀ j, j ≠ v → (fderiv ℝ Φ (b₀ • b v)) (b j) = 0) := by
  classical
  let Φ := symmetricStripPolynomial ell k ε
  have hS' : (S.1 : Set (Ambient d)) = {w | Φ w ≤ 1} := hS
  obtain ⟨hΦ, _, _, _, _⟩ := symmetricStripPolynomial_properties ell k hk ε hε
  let v : Fin d := ⟨0, by omega⟩
  let h : Fin d := ⟨1, by omega⟩
  have hhv : h ≠ v := by
    intro he
    exact (by decide : (1:ℕ) ≠ 0) (congrArg Fin.val he)
  obtain ⟨p,hp,hmax⟩ := S.1.isCompact.exists_isMaxOn S.1.nonempty continuous_norm.continuousOn
  have hmax' : ∀ w ∈ (S.1 : Set (Ambient d)), ‖w‖ ≤ ‖p‖ := fun _ hw ↦ hmax hw
  obtain ⟨r, hr, hBall⟩ := creaseB_inball S
  let q : Ambient d := EuclideanSpace.single v (1:ℝ)
  have hqn : ‖q‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one v
  have hsample : (r/2) • q ∈ (S.1 : Set (Ambient d)) := hBall (by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < r/2 by positivity), hqn, mul_one]
    linarith)
  let b₀ := ‖p‖
  have hb₀ : 0 < b₀ := by
    have hh := hmax' _ hsample
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < r/2 by positivity), hqn, mul_one] at hh
    exact (show 0 < r/2 by positivity).trans_le hh
  have hple : Φ p ≤ 1 := by rwa [hS'] at hp
  have hpLvl : Φ p = 1 := by
    refine le_antisymm hple ?_
    by_contra hn
    have hlt : Φ p < 1 := lt_of_not_ge hn
    have hopen : IsOpen {t : ℝ | Φ (t • p) < 1} :=
      isOpen_lt (hΦ.continuous.comp (continuous_id.smul continuous_const)) continuous_const
    obtain ⟨δ, hδ, hdisk⟩ := Metric.isOpen_iff.mp hopen 1 (by simpa using hlt)
    let t := 1 + δ/2
    have ht : 1 < t := by dsimp [t]; linarith
    have ht' : t ∈ Metric.ball (1:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [t]
      rw [add_sub_cancel_left, abs_of_pos (show 0 < δ/2 by positivity)]
      linarith
    have htS : t • p ∈ (S.1 : Set (Ambient d)) := by
      rw [hS']
      exact (show Φ (t • p) < 1 from hdisk ht').le
    have htn := hmax' _ htS
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht)] at htn
    exact (not_le_of_gt (show ‖p‖ < t * ‖p‖ by nlinarith [mul_pos (sub_pos.mpr ht) hb₀])) htn
  let e : Ambient d := b₀⁻¹ • p
  have he : ‖e‖ = 1 := by
    rw [show ‖e‖ = b₀⁻¹ * b₀ by
      dsimp [e, b₀]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb₀)]]
    exact inv_mul_cancel₀ hb₀.ne'
  have : Subsingleton ↥({v} : Set (Fin d)) :=
    ⟨fun a b ↦ Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  have horth : Orthonormal ℝ (({v} : Set (Fin d)).domRestrict (fun _ : Fin d ↦ e)) :=
    orthonormal_subsingleton_iff.mpr (fun _ ↦ he)
  have hcard : Module.finrank ℝ (Ambient d) = Fintype.card (Fin d) := finrank_euclideanSpace
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  have hbv : b v = e := hb v (Set.mem_singleton v)
  have hunit : ‖b v‖ = 1 := b.orthonormal.norm_eq_one v
  have hpAxis : b₀ • b v = p := by
    rw [hbv]
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hb₀.ne', one_smul]
  let D := fderiv ℝ Φ p
  have horad : 0 < D p := (symmetricStripPolynomial_radial_derivative ell k hk ε hε p).2 hpLvl
  have hVert : 0 < D (b v) := by
    rw [← hpAxis, map_smul, smul_eq_mul] at horad
    exact pos_of_mul_pos_right horad hb₀.le
  have hHoriz : ∀ j, j ≠ v → D (b j) = 0 := by
    intro j hj
    by_contra hn
    let w := - (D (b v) + 1) / D (b j)
    let u := b v + w • b j
    have hDu : D u = -1 := by
      dsimp [u,w]
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
      ring
    have hpu : inner ℝ p u = b₀ := by
      rw [← hpAxis]
      dsimp [u]
      rw [real_inner_smul_left, inner_add_right, real_inner_smul_right,
        b.orthonormal.inner_eq_zero (Ne.symm hj), real_inner_self_eq_norm_sq, hunit]
      ring
    have hdr := creaseB_line_hasDeriv (hΦ.differentiable (by simp) p) u
    have hdr' : HasDerivAt (fun s : ℝ ↦ Φ (p+s • u)) (-1) 0 := hDu ▸ hdr
    have hevent := creaseB_right_decrease hdr' (by norm_num)
    obtain ⟨t, ht, hsmall⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and hevent).exists
    have htS : p + t • u ∈ (S.1 : Set (Ambient d)) := by
      rw [hS']
      have hh : Φ (p+t • u) < Φ p := by simpa only [zero_add, zero_smul, add_zero] using hsmall
      exact hh.le.trans hple
    have hsquare : ‖p‖^2 < ‖p+t • u‖^2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hpu]
      nlinarith [mul_pos ht hb₀, sq_nonneg ‖t • u‖]
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) (hmax' _ htS) 2)) hsquare
  refine ⟨b,v,h,b₀,hhv,hb₀,hunit,?_, hmax', ?_, ?_⟩
  · rwa [hpAxis]
  · rwa [hpAxis]
  · simpa only [hpAxis] using hHoriz

private noncomputable def creaseBCost {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (a : ℝ) (w : Ambient d) : ℝ :=
  (∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j w|) + max (|creaseCoordinate b h w|-a) 0

private theorem creaseB_coord_affine {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (i : Fin d) (s t : ℝ) (x y : Ambient d) :
    creaseCoordinate b i (s • x + t • y) = s*creaseCoordinate b i x+t*creaseCoordinate b i y := by
  unfold creaseCoordinate
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

private theorem creaseB_abs_combo {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (i : Fin d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Ambient d) :
    |creaseCoordinate b i (s • x+t • y)| ≤
      s*|creaseCoordinate b i x|+t*|creaseCoordinate b i y| := by
  rw [creaseB_coord_affine]
  simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using
    abs_add_le (s*creaseCoordinate b i x) (t*creaseCoordinate b i y)

private theorem creaseB_cost_convex {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (a : ℝ) : ConvexOn ℝ Set.univ (creaseBCost b v h a) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy s t hs ht hst
  change creaseBCost b v h a (s • x+t • y) ≤ s*creaseBCost b v h a x+t*creaseBCost b v h a y
  have hsums : (∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j (s • x+t • y)|) ≤
      s*(∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j x|) +
      t*(∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j y|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ creaseB_abs_combo b j hs ht x y
  have hhinge : max (|creaseCoordinate b h (s • x+t • y)|-a) 0 ≤
      s*max (|creaseCoordinate b h x|-a) 0 + t*max (|creaseCoordinate b h y|-a) 0 := by
    apply max_le
    · have hh := creaseB_abs_combo b h hs ht x y
      have h₁ := mul_le_mul_of_nonneg_left
        (le_max_left (|creaseCoordinate b h x|-a) 0) hs
      have h₂ := mul_le_mul_of_nonneg_left
        (le_max_left (|creaseCoordinate b h y|-a) 0) ht
      nlinarith [congrArg (fun r : ℝ ↦ r*a) hst]
    · exact add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _))
  unfold creaseBCost
  linarith

private theorem creaseB_cost_continuous {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (a : ℝ) : Continuous (creaseBCost b v h a) := by
  have hcoordinate (i : Fin d) : Continuous (creaseCoordinate b i) :=
    continuous_const.inner continuous_id
  unfold creaseBCost
  exact (continuous_finsetSum _ (fun i _ ↦ (hcoordinate i).abs)).add
    (((hcoordinate h).abs.sub continuous_const).max continuous_const)

private theorem creaseB_cost_nonneg {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (a : ℝ) (w : Ambient d) : 0 ≤ creaseBCost b v h a w :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right _ _)

private theorem creaseB_cost_le_norm {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) {a : ℝ} (ha : 0 ≤ a) (w : Ambient d) :
    creaseBCost b v h a w ≤ ((d : ℝ)+1)*‖w‖ := by
  have hc (j : Fin d) : |creaseCoordinate b j w| ≤ ‖w‖ := by
    unfold creaseCoordinate
    rw [← one_mul ‖w‖, ← b.orthonormal.norm_eq_one j]
    exact abs_real_inner_le_norm (b j) w
  have hs : (∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j w|) ≤ (d : ℝ)*‖w‖ := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase v, ‖w‖ := Finset.sum_le_sum fun j _ ↦ hc j
      _ = ((Finset.univ.erase v).card : ℝ)*‖w‖ := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have hvcard : (Finset.univ.erase v).card ≤ d := by
          simp
        exact_mod_cast hvcard) (norm_nonneg _)
  have hh : max (|creaseCoordinate b h w|-a) 0 ≤ ‖w‖ :=
    max_le ((sub_le_self _ ha).trans (hc h)) (norm_nonneg _)
  unfold creaseBCost
  linarith

private theorem creaseB_level_even {d : ℕ} {Φ : Ambient d → ℝ} (hΦ : ∀ w, Φ (-w) = Φ w)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ) (w : Ambient d) :
    creaseLevel Φ b v h κ a (-w) = creaseLevel Φ b v h κ a w := by
  simp only [creaseLevel, hΦ, creaseCoordinate, inner_neg_right, abs_neg]

private theorem creaseB_level_continuous {d : ℕ} {Φ : Ambient d → ℝ} (hΦ : Continuous Φ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ) :
    Continuous (creaseLevel Φ b v h κ a) :=
  hΦ.add (continuous_const.mul (creaseB_cost_continuous b v h a))

private theorem creaseB_level_strict {d : ℕ} {Φ : Ambient d → ℝ}
    (hΦ : StrictConvexOn ℝ Set.univ Φ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) :
    StrictConvexOn ℝ Set.univ (creaseLevel Φ b v h κ a) :=
  hΦ.add_convexOn ((creaseB_cost_convex b v h a).smul hκ)

private theorem creaseB_section_coords {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (hv : h ≠ v)
    (a : ℝ) (i : Fin 3) (z : ℝ) (j : Fin d) :
    creaseCoordinate b j (creaseSectionPoint b v h a i z) =
      if j = h then creaseTipOffset a i else if j = v then z else 0 := by
  unfold creaseSectionPoint creaseCoordinate
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases hj : j = h
  · subst j
    rw [b.orthonormal.inner_eq_zero hv, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    simp
  · rw [b.orthonormal.inner_eq_zero hj, ite_eq_right hj]
    by_cases hjv : j = v
    · subst j
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
      simp
    · rw [b.orthonormal.inner_eq_zero hjv, ite_eq_right hjv]
      ring

private theorem creaseB_abs_offset {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) :
    |creaseTipOffset a i| ≤ a := by
  fin_cases i <;> simp [creaseTipOffset, abs_of_nonneg ha, ha]

private theorem creaseB_section_level {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (hv : h ≠ v)
    (κ : ℝ) {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) (z : ℝ) :
    creaseLevel Φ b v h κ a (creaseSectionPoint b v h a i z) =
      Φ (creaseSectionPoint b v h a i z)+κ*|creaseTipOffset a i| := by
  have hs : (∑ j ∈ Finset.univ.erase v, |creaseCoordinate b j (creaseSectionPoint b v h a i z)|) =
      |creaseTipOffset a i| := by
    rw [Finset.sum_eq_single h]
    · simp [creaseB_section_coords b v h hv]
    · intro j hj hne
      have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
      simp [creaseB_section_coords b v h hv, hne, hjv]
    · intro hm
      exact (hm (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ h⟩)).elim
  rw [creaseLevel, hs, creaseB_section_coords b v h hv, ite_eq_left rfl,
    max_eq_right (sub_nonpos.mpr (creaseB_abs_offset ha i)), add_zero]

private theorem creaseB_section_reflect {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (a : ℝ) (i : Fin 3) (z : ℝ) :
    creaseSectionPoint b v h a (creaseOppositeSection i) (-z) =
      -creaseSectionPoint b v h a i z := by
  have he : creaseTipOffset a (creaseOppositeSection i) = -creaseTipOffset a i := by
    fin_cases i <;> simp [creaseTipOffset, creaseOppositeSection]
  rw [creaseSectionPoint, creaseSectionPoint, he, neg_smul, neg_smul, neg_add]

private theorem creaseB_line_strict {d : ℕ} {J : Ambient d → ℝ} (hJ : StrictConvexOn ℝ Set.univ J)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (hv : h ≠ v)
    (a : ℝ) (i : Fin 3) :
    StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ J (creaseSectionPoint b v h a i z)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy hxy s t hs ht hst
  let A := creaseSectionPoint b v h a i
  have hinj : A x ≠ A y := by
    intro he
    have hh := congrArg (creaseCoordinate b v) he
    exact hxy (by simpa [A, creaseB_section_coords b v h hv, Ne.symm hv] using hh)
  have heq : A (s • x + t • y) = s • A x + t • A y := by
    change creaseTipOffset a i • b h + (s*x+t*y) • b v =
      s • (creaseTipOffset a i • b h+x • b v) + t • (creaseTipOffset a i • b h+y • b v)
    calc
      _ = (s+t) • (creaseTipOffset a i • b h)+(s*x+t*y) • b v := by rw [hst,one_smul]
      _ = _ := by module
  change J (A (s • x+t • y)) < s • J (A x)+t • J (A y)
  rw [heq]
  exact hJ.2 (Set.mem_univ (A x)) (Set.mem_univ (A y)) hinj hs ht hst

private theorem creaseB_one_between {f : ℝ → ℝ} (hf : Continuous f)
    {l u : ℝ} (hlu : l < u) (hl : f l < 1) (hu : 1 < f u) :
    ∃ z ∈ Set.Ioo l u, f z = 1 := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hlu.le hf.continuousOn ⟨hl.le,hu.le⟩
  refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩,he⟩
  · intro heq
    rw [←heq] at he
    exact (ne_of_lt hl) he
  · intro heq
    rw [heq] at he
    exact (ne_of_gt hu) he

private theorem creaseB_lt_between {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {l u z : ℝ} (hz : z ∈ Set.Ioo l u) (hl : f l ≤ 1) (hu : f u ≤ 1) : f z < 1 := by
  have hlz : l < u := hz.1.trans hz.2
  have hm : z ∈ openSegment ℝ l u := by rwa [openSegment_eq_Ioo hlz]
  exact (hf.lt_on_openSegment (Set.mem_univ l) (Set.mem_univ u) hlz.ne hm).trans_le (max_le hl hu)

private theorem creaseB_root_interval {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {l u : ℝ} (hl : l < 0) (hu : 0 < u) (h0 : f 0 < 1) (hle : f l = 1) (hue : f u = 1) :
    (∀ z, f z ≤ 1 ↔ z ∈ Set.Icc l u) ∧ (∀ z, f z = 1 ↔ z = l ∨ z = u) := by
  have hMem (z : ℝ) : f z ≤ 1 ↔ z ∈ Set.Icc l u := by
    constructor
    · intro hz
      constructor
      · by_contra h
        exact (ne_of_lt (creaseB_lt_between hf ⟨lt_of_not_ge h,hl⟩ hz h0.le)) hle
      · by_contra h
        exact (ne_of_lt (creaseB_lt_between hf ⟨hu,lt_of_not_ge h⟩ h0.le hz)) hue
    · intro hz
      by_cases h₁ : z = l
      · rw [h₁,hle]
      by_cases h₂ : z = u
      · rw [h₂,hue]
      exact (creaseB_lt_between hf ⟨lt_of_le_of_ne hz.1 (Ne.symm h₁),
        lt_of_le_of_ne hz.2 h₂⟩ hle.le hue.le).le
  refine ⟨hMem,?_⟩
  intro z
  constructor
  · intro hz
    have hm := (hMem z).mp hz.le
    by_contra! hn
    exact (ne_of_lt (creaseB_lt_between hf ⟨lt_of_le_of_ne hm.1 (Ne.symm hn.1),
      lt_of_le_of_ne hm.2 hn.2⟩ hle.le hue.le)) hz
  · rintro (rfl|rfl)
    · exact hle
    · exact hue

private theorem creaseB_radial_increasing {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    {e : Ambient d} (he : ‖e‖ = 1) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    symmetricStripPolynomial ell k ε (r • e) < symmetricStripPolynomial ell k ε (s • e) := by
  have hs : 0 ≤ s := hr.trans hrs.le
  have hev : Even (2*k) := ⟨k,by omega⟩
  have hsum : (∑ i, (ell i (r • e))^(2*k)) ≤ ∑ i, (ell i (s • e))^(2*k) := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [map_smul,smul_eq_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrs.le _) (hev.pow_nonneg _)
  have hquad : ε*‖r • e‖^2 < ε*‖s • e‖^2 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,
      abs_of_nonneg hs,he,mul_one,mul_one]
    exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ hr hs).mpr hrs) hε
  unfold symmetricStripPolynomial
  exact add_lt_add_of_le_of_lt hsum hquad

private theorem creaseB_near_vertical_section {d : ℕ} {Φ : Ambient d → ℝ}
    (hΦ : Continuous Φ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (hv : h ≠ v) (κ z : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 ≤ a → a < a₀ → ∀ i : Fin 3,
      |creaseLevel Φ b v h κ a (creaseSectionPoint b v h a i z) - Φ (z • b v)| < τ := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hΦ.continuousAt (τ/2) (by positivity)
  let a₀ := min δ ((τ/2)/(‖κ‖+1))
  have ha₀ : 0 < a₀ := lt_min hδ (by positivity)
  refine ⟨a₀,ha₀,?_⟩
  intro a ha hsmall i
  have h₁ : a < δ := hsmall.trans_le (min_le_left _ _)
  have h₂ : a < (τ/2)/(‖κ‖+1) := hsmall.trans_le (min_le_right _ _)
  have hd : dist (creaseSectionPoint b v h a i z) (z • b v) < δ := by
    rw [dist_eq_norm,creaseSectionPoint,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      b.orthonormal.norm_eq_one,mul_one]
    exact (creaseB_abs_offset ha i).trans_lt h₁
  have hp := hcont hd
  rw [Real.dist_eq] at hp
  have hk : |κ * (|creaseTipOffset a i|)| ≤ ‖κ‖*a := by
    rw [abs_mul,abs_of_nonneg (abs_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (creaseB_abs_offset ha i) (abs_nonneg _)
  have hk' : ‖κ‖*a < τ/2 := by
    have h₃ := (lt_div_iff₀ (show 0 < ‖κ‖+1 by positivity)).mp h₂
    nlinarith
  rw [creaseB_section_level Φ b v h hv κ ha,add_sub_right_comm]
  refine (abs_add_le _ _).trans_lt ?_
  linarith [hp, hk.trans_lt hk']

private theorem creaseB_positive_roots_near {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (hv : h ≠ v) (κ : ℝ)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (hp : symmetricStripPolynomial ell k ε (b₀ • b v) = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 ≤ a → a < a₀ → ∀ i : Fin 3, ∃ z : ℝ,
      0 < z ∧ creaseLevel (symmetricStripPolynomial ell k ε) b v h κ a
        (creaseSectionPoint b v h a i z) = 1 ∧ |z-b₀| < δ := by
  let Φ := symmetricStripPolynomial ell k ε
  have hΦ : Continuous Φ := (symmetricStripPolynomial_properties ell k hk ε hε).1.continuous
  let r := min (δ/2) (b₀/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrδ : r ≤ δ/2 := min_le_left _ _
  have hrb : r ≤ b₀/2 := min_le_right _ _
  let l := b₀-r
  let u := b₀+r
  have hl : 0 < l := by dsimp [l]; linarith
  have hlb : l < b₀ := by dsimp [l]; linarith
  have hbu : b₀ < u := by dsimp [u]; linarith
  have hunit := b.orthonormal.norm_eq_one v
  have hlow : Φ (l • b v) < 1 := by
    rw [← hp]
    exact creaseB_radial_increasing ell k ε hε hunit hl.le hlb
  have hup : 1 < Φ (u • b v) := by
    rw [← hp]
    exact creaseB_radial_increasing ell k ε hε hunit hb₀.le hbu
  obtain ⟨aL,haL,hL⟩ := creaseB_near_vertical_section hΦ b v h hv κ l (sub_pos.mpr hlow)
  obtain ⟨aU,haU,hU⟩ := creaseB_near_vertical_section hΦ b v h hv κ u (sub_pos.mpr hup)
  refine ⟨min aL aU,lt_min haL haU,?_⟩
  intro a ha ha₀ i
  let f (z : ℝ) := creaseLevel Φ b v h κ a (creaseSectionPoint b v h a i z)
  have hfl : f l < 1 := by
    have hh := (abs_lt.mp (hL a ha (ha₀.trans_le (min_le_left _ _)) i)).2
    dsimp [f]; linarith
  have hfu : 1 < f u := by
    have hh := (abs_lt.mp (hU a ha (ha₀.trans_le (min_le_right _ _)) i)).1
    dsimp [f]; linarith
  have hc : Continuous f := (creaseB_level_continuous hΦ b v h κ a).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨z,hz,he⟩ := creaseB_one_between hc (hlb.trans hbu) hfl hfu
  refine ⟨z,hl.trans hz.1, he, abs_lt.mpr ?_⟩
  exact ⟨by linarith [hz.1, show l = b₀-r from rfl],
    by linarith [hz.2, show u = b₀+r from rfl]⟩

private theorem creaseB_even_fderiv_neg {d : ℕ} {Φ : Ambient d → ℝ}
    (hΦ : Differentiable ℝ Φ) (he : ∀ w, Φ (-w) = Φ w) (p q : Ambient d) :
    (fderiv ℝ Φ (-p)) q = -(fderiv ℝ Φ p) q := by
  have hplus := creaseB_line_hasDeriv (hΦ p) q
  have hminus := creaseB_line_hasDeriv (hΦ (-p)) q
  have hcomp := hplus.comp_of_eq (0:ℝ) (hasDerivAt_neg (x := (0:ℝ))) (by simp : (0:ℝ) = -(0:ℝ))
  have heq : (fun t : ℝ ↦ Φ (-p+t • q)) = ((fun t : ℝ ↦ Φ (p+t • q)) ∘ Neg.neg) := by
    funext t
    change Φ (-p+t • q) = Φ (p+(-t) • q)
    rw [← he (p+(-t) • q)]
    simp [add_comm]
  rw [heq] at hminus
  exact hminus.deriv.symm.trans (by simpa using hcomp.deriv)

private theorem creaseB_derivative_near {d : ℕ} {Φ : Ambient d → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d)
    {p : Ambient d} {κ : ℝ} (hκ : 0 < κ)
    (hVert : 0 < (fderiv ℝ Φ p) (b v))
    (hHoriz : ∀ j, j ≠ v → (fderiv ℝ Φ p) (b j) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Ambient d, dist w p < δ →
      0 < (fderiv ℝ Φ w) (b v) ∧
      (∀ j, j ≠ v → |(fderiv ℝ Φ w) (b j)| < κ/2) := by
  let m := min (κ/2) (((fderiv ℝ Φ p) (b v))/2)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hC : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  obtain ⟨δ,hδ,hD⟩ := Metric.continuousAt_iff.mp hC.continuousAt m hm
  refine ⟨δ,hδ,?_⟩
  intro w hw
  have hgap := hD hw
  rw [dist_eq_norm] at hgap
  have hh (j : Fin d) : |(fderiv ℝ Φ w) (b j) - (fderiv ℝ Φ p) (b j)| < m := by
    calc
      _ = ‖(fderiv ℝ Φ w - fderiv ℝ Φ p) (b j)‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ Φ w - fderiv ℝ Φ p‖ * ‖b j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [b.orthonormal.norm_eq_one,mul_one]
      _ < m := hgap
  refine ⟨?_,?_⟩
  · have hm' : m ≤ ((fderiv ℝ Φ p) (b v))/2 := min_le_right _ _
    linarith [(abs_lt.mp (hh v)).1]
  · intro j hj
    have hlow := hh j
    rw [hHoriz j hj,sub_zero] at hlow
    exact hlow.trans_le (min_le_left _ _)

private theorem creaseB_sublevel {d : ℕ} {J : Ambient d → ℝ}
    (hC : Continuous J) (hS : StrictConvexOn ℝ Set.univ J)
    (he : ∀ w, J (-w) = J w) (h0 : J 0 < 1) {O : Set (Ambient d)}
    (hO : IsCompact O) (hout : {w | J w ≤ 1} ⊆ O) :
    ∃ K : SymmetricBody d, (K.1 : Set (Ambient d)) = {w | J w ≤ 1} ∧
      StrictConvex ℝ (K.1 : Set (Ambient d)) ∧ {w | J w < 1} ⊆ interior (K.1 : Set (Ambient d)) := by
  let Q : Set (Ambient d) := {w | J w ≤ 1}
  have hinter : {w | J w < 1} ⊆ interior Q :=
    interior_maximal (fun _ hx ↦ (show J _ < 1 from hx).le) (isOpen_lt hC continuous_const)
  have hQ : StrictConvex ℝ Q := by
    intro x hx y hy hxy a b ha hb hab
    exact hinter ((hS.lt_on_open_segment' (Set.mem_univ x) (Set.mem_univ y)
      hxy ha hb hab).trans_le (max_le hx hy))
  have hqc : IsCompact Q := hO.of_isClosed_subset (isClosed_le hC continuous_const) hout
  let K : SymmetricBody d :=
    ⟨⟨Q,hQ.convex,hqc,⟨0,h0.le⟩⟩,
      (fun w hw ↦ by change J (-w) ≤ 1; rw [he]; exact hw),
      ⟨0,hinter h0⟩⟩
  exact ⟨K,rfl,hQ,hinter⟩

private theorem creaseB_opposite_involutive (i : Fin 3) :
    creaseOppositeSection (creaseOppositeSection i) = i := by
  fin_cases i <;> decide

private theorem creaseB_offsets_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (creaseTipOffset a) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (simp [creaseTipOffset] at h; linarith)

private theorem creaseB_section_distance {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    {a : ℝ} (ha : 0 ≤ a) (i : Fin 3) (z b₀ : ℝ) :
    dist (creaseSectionPoint b v h a i z) (b₀ • b v) ≤ a + |z-b₀| := by
  rw [dist_eq_norm, creaseSectionPoint]
  have he : creaseTipOffset a i • b h+z • b v-b₀ • b v =
      creaseTipOffset a i • b h+(z-b₀) • b v := by module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,b.orthonormal.norm_eq_one,
    b.orthonormal.norm_eq_one,mul_one,mul_one]
  linarith only [creaseB_abs_offset ha i]

private theorem creaseB_true_sections {d : ℕ} {Φ : Ambient d → ℝ}
    (hΦ : Differentiable ℝ Φ) (hEven : ∀ w, Φ (-w) = Φ w)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (hv : h ≠ v)
    {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (K : SymmetricBody d)
    (hK : (K.1 : Set (Ambient d)) = {w | creaseLevel Φ b v h κ a w ≤ 1})
    (hStrict : StrictConvex ℝ (K.1 : Set (Ambient d)))
    (hJStrict : StrictConvexOn ℝ Set.univ (creaseLevel Φ b v h κ a))
    (zUpper : Fin 3 → ℝ)
    (h0 : ∀ i, creaseLevel Φ b v h κ a (creaseSectionPoint b v h a i 0) < 1)
    (hUpper : ∀ i, 0 < zUpper i ∧
      creaseLevel Φ b v h κ a (creaseSectionPoint b v h a i (zUpper i)) = 1)
    (hDeriv : ∀ i, 0 < (fderiv ℝ Φ (creaseSectionPoint b v h a i (zUpper i))) (b v) ∧
      ∀ j, j ≠ v → |(fderiv ℝ Φ (creaseSectionPoint b v h a i (zUpper i))) (b j)| < κ/2)
    (hPair : creaseSectionPoint b v h a 0 (zUpper 0) -
      creaseSectionPoint b v h a 1 (zUpper 1) ∈ interior (K.1 : Set (Ambient d))) :
    CreasedSixTipSections Φ b v h κ a K (fun i ↦ -zUpper (creaseOppositeSection i)) zUpper := by
  let J := creaseLevel Φ b v h κ a
  let zLower (i : Fin 3) := -zUpper (creaseOppositeSection i)
  let upper (i : Fin 3) := creaseSectionPoint b v h a i (zUpper i)
  let lower (i : Fin 3) := creaseSectionPoint b v h a i (zLower i)
  have href (i : Fin 3) : lower i = -upper (creaseOppositeSection i) := by
    have h := creaseB_section_reflect b v h a (creaseOppositeSection i) (zUpper (creaseOppositeSection i))
    rw [creaseB_opposite_involutive] at h
    exact h
  have hLower (i : Fin 3) : zLower i < 0 ∧ J (lower i) = 1 := by
    refine ⟨neg_neg_of_pos (hUpper _).1,?_⟩
    rw [href]
    change creaseLevel Φ b v h κ a (-upper (creaseOppositeSection i)) = 1
    rw [creaseB_level_even hEven]
    exact (hUpper _).2
  have hInt (i : Fin 3) : (∀ z, J (creaseSectionPoint b v h a i z) ≤ 1 ↔
        z ∈ Set.Icc (zLower i) (zUpper i)) ∧
      (∀ z, J (creaseSectionPoint b v h a i z) = 1 ↔ z = zLower i ∨ z = zUpper i) :=
    creaseB_root_interval (creaseB_line_strict hJStrict b v h hv a i)
      (hLower i).1 (hUpper i).1 (h0 i) (hLower i).2 (hUpper i).2
  have hMem (i : Fin 3) (z : ℝ) : creaseSectionPoint b v h a i z ∈ (K.1 : Set (Ambient d)) ↔
      z ∈ Set.Icc (zLower i) (zUpper i) := by
    rw [hK]
    exact (hInt i).1 z
  have hfront (i : Fin 3) (z : ℝ) (hz : z = zLower i ∨ z = zUpper i) :
      creaseSectionPoint b v h a i z ∈ frontier (K.1 : Set (Ambient d)) := by
    have hl : zLower i ≤ zUpper i := (hLower i).1.le.trans (hUpper i).1.le
    rw [K.1.isClosed.frontier_eq]
    have hzmem : z ∈ Set.Icc (zLower i) (zUpper i) := by
      rcases hz with h|h
      · rw [h]; exact Set.left_mem_Icc.mpr hl
      · rw [h]; exact Set.right_mem_Icc.mpr hl
    refine ⟨(hMem i z).mpr hzmem,?_⟩
    intro hInside
    let A := creaseSectionPoint b v h a i
    have hA : Continuous A := continuous_const.add (continuous_id.smul continuous_const)
    have ht : A ⁻¹' interior (K.1 : Set (Ambient d)) ⊆ interior (Set.Icc (zLower i) (zUpper i)) :=
      interior_maximal (fun t ht ↦ (hMem i t).mp (interior_subset ht)) (isOpen_interior.preimage hA)
    have hh := ht (show z ∈ A ⁻¹' interior (K.1 : Set (Ambient d)) from hInside)
    rw [interior_Icc] at hh
    rcases hz with h|h
    · exact (ne_of_lt hh.1) h.symm
    · exact (ne_of_lt hh.2) h
  have hsep (i j : Fin 3) (hij : i ≠ j) : upper i ≠ upper j ∧ upper i ≠ -upper j := by
    constructor
    · intro hh
      have he := congrArg (creaseCoordinate b h) hh
      apply hij
      exact creaseB_offsets_injective ha (by simpa [upper, creaseB_section_coords b v h hv] using he)
    · intro hh
      have hz := congrArg (creaseCoordinate b v) hh
      have hz' : zUpper i = -zUpper j := by
        simpa [upper,creaseCoordinate,creaseSectionPoint,inner_add_right,real_inner_smul_right,
          inner_neg_right,b.orthonormal.inner_eq_zero (Ne.symm hv),
          real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one] using hz
      linarith [(hUpper i).1,(hUpper j).1]
  have hdbl {x y : Ambient d} (hx : x ∈ (K.1 : Set (Ambient d))) (hy : y ∈ (K.1 : Set (Ambient d)))
      (hne : x ≠ y) : x+y ∈ interior ((2:ℝ) • (K.1 : Set (Ambient d))) := by
    have hseg : midpoint ℝ x y ∈ openSegment ℝ x y := midpoint_mem_openSegment x y
    have hmid := hStrict.openSegment_subset hx hy hne hseg
    rw [interior_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    refine ⟨midpoint ℝ x y,hmid,?_⟩
    change (2:ℝ) • midpoint ℝ x y = x+y
    rw [midpoint_eq_smul_add,smul_smul,mul_invOf_self,one_smul]
  have hmix (i j : Fin 3) (hij : i ≠ j) :
      upper i+upper j ∈ interior ((2:ℝ) • (K.1 : Set (Ambient d))) ∧
      upper i-upper j ∈ interior ((2:ℝ) • (K.1 : Set (Ambient d))) := by
    have hm (i) : upper i ∈ (K.1 : Set (Ambient d)) :=
      (hMem i _).mpr ⟨(hLower i).1.le.trans (hUpper i).1.le,le_rfl⟩
    exact ⟨hdbl (hm i) (hm j) (hsep i j hij).1,
      by simpa only [sub_eq_add_neg] using hdbl (hm i) (K.2.1 _ (hm j)) (hsep i j hij).2⟩
  refine ⟨hv,hκ,ha,hK,hStrict,(fun i ↦ (hUpper i).1),(fun i ↦ (hLower i).1),
    hMem,(fun i ↦ (hInt i).2), (fun _ ↦ rfl),
    (fun i ↦ hfront i _ (Or.inl rfl)),(fun i ↦ hfront i _ (Or.inr rfl)),
    (fun i ↦ (hDeriv i).1),?_,?_,hsep,hmix,hPair⟩
  · intro i
    change (fderiv ℝ Φ (lower i)) (b v) < 0
    rw [href,creaseB_even_fderiv_neg hΦ hEven]
    exact neg_neg_of_pos (hDeriv _).1
  · intro i j hj
    change |(fderiv ℝ Φ (lower i)) (b j)| < κ/2 ∧
      |(fderiv ℝ Φ (upper i)) (b j)| < κ/2
    rw [href,creaseB_even_fderiv_neg hΦ hEven,abs_neg]
    exact ⟨(hDeriv _).2 j hj,(hDeriv i).2 j hj⟩


/-- One fixed frame, crease strength and inball work for every sufficiently
small positive displacement. The last clause is the actual right-hand
convergence of the six section heights, stated as a one-sided epsilon–delta condition. -/
theorem exists_creased_six_tip_family {d : ℕ} (hd : 2 ≤ d)
    (L : SymmetricBody d) (η : ℝ) (hη : 0 < η) (hη₁ : η < 1) :
    ∃ (M : ℕ) (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε : ℝ)
      (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (b₀ κ ρ a₀ : ℝ)
      (K : ℝ → SymmetricBody d) (zLower zUpper : ℝ → Fin 3 → ℝ),
      let Φ := symmetricStripPolynomial ell k ε
      h ≠ v ∧ 0 < k ∧ 0 < ε ∧ 0 < b₀ ∧ 0 < κ ∧ 0 < ρ ∧ 0 < a₀ ∧ ‖b v‖ = 1 ∧
      Φ (b₀ • b v) = 1 ∧
      0 < (fderiv ℝ Φ (b₀ • b v)) (b v) ∧
      (∀ j, j ≠ v → (fderiv ℝ Φ (b₀ • b v)) (b j) = 0) ∧
      Metric.closedBall (0 : Ambient d) ρ ⊆ (1 - η) • (L.1 : Set (Ambient d)) ∧
      (∀ a : ℝ, 0 < a → a < a₀ →
        CreasedSixTipSections Φ b v h κ a (K a) (zLower a) (zUpper a) ∧
        zLower a 0 = -b₀ ∧ zUpper a 0 = b₀ ∧
        (1 - η) • (L.1 : Set (Ambient d)) ⊆ {w | creaseLevel Φ b v h κ a w < 1} ∧
        {w | creaseLevel Φ b v h κ a w < 1} ⊆ ((K a).1 : Set (Ambient d)) ∧
        ((K a).1 : Set (Ambient d)) ⊆ {w | Φ w ≤ 1} ∧
        {w | Φ w ≤ 1} ⊆ (1 + η) • (L.1 : Set (Ambient d)) ∧
        (∀ R : ℝ, 0 ≤ R →
          (∀ w ∈ (L.1 : Set (Ambient d)), ‖w‖ ≤ R) → dist (K a) L ≤ η * R)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ aδ : ℝ, 0 < aδ ∧
        ∀ a : ℝ, 0 < a → a < a₀ → a < aδ →
          ∀ i, |zUpper a i - b₀| < δ ∧ |zLower a i + b₀| < δ) := by
  classical
  obtain ⟨M,ell,k,ε,μ,S,hk,hε,hμ,_,hmargin,hS,_,_,hSout,_,_,_,_⟩ :=
    exists_symmetric_strip_polynomial_approximation hd L η hη hη₁
  let Φ := symmetricStripPolynomial ell k ε
  obtain ⟨hΦ,hStrong,_,hEven,_⟩ := symmetricStripPolynomial_properties ell k hk ε hε
  obtain ⟨b,v,h,b₀,hv,hb₀,hunit,hp,hmax,hVert,hHoriz⟩ :=
    symmetricStripPolynomial_exists_max_radius_frame hd ell k hk ε hε S hS
  let Ls := (L.1 : Set (Ambient d))
  let I := (1-η) • Ls
  let O := (1+η) • Ls
  let P := b₀ • b v
  have hp' : Φ P = 1 := hp
  have hVert' : 0 < (fderiv ℝ Φ P) (b v) := hVert
  have hHoriz' : ∀ j, j ≠ v → (fderiv ℝ Φ P) (b j) = 0 := hHoriz
  have ht : 0 < 1-η := sub_pos.mpr hη₁
  obtain ⟨r,hr,hball⟩ := creaseB_inball L
  let ρ := (1-η)*r
  have hρ : 0 < ρ := mul_pos ht hr
  have hρI : Metric.closedBall (0 : Ambient d) ρ ⊆ I := by
    intro w hw
    refine ⟨(1-η)⁻¹ • w,hball ?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht),← div_eq_inv_mul,div_le_iff₀ ht,mul_comm r]
      exact (show ‖w‖ ≤ ρ by simpa only [Metric.mem_closedBall,dist_zero_right] using hw)
    · change (1-η) • ((1-η)⁻¹ • w) = w
      rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  obtain ⟨rI,hrI⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Ambient d)).mp
    (L.1.isCompact.smul (1-η)).isBounded
  let R := max (1:ℝ) rI
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hR' : ∀ w ∈ I, ‖w‖ ≤ R := by
    intro w hw
    have hh := Metric.mem_closedBall.mp (hrI hw)
    rw [dist_zero_right] at hh
    exact hh.trans (le_max_right _ _)
  let C := ((d : ℝ)+1)*R
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  let κ := μ/(2*(C+1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκC : κ*C < μ := by
    dsimp [κ]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0 < 2*(C+1))).mpr
      (by nlinarith [mul_nonneg hμ.le hC₀])
  let J (a : ℝ) := creaseLevel Φ b v h κ a
  have hJK {a : ℝ} (ha : 0 ≤ a) : I ⊆ {w | J a w < 1} := by
    intro w hw
    have hh := hmargin w hw
    have hcost : creaseBCost b v h a w ≤ C :=
      (creaseB_cost_le_norm b v h ha w).trans
        (mul_le_mul_of_nonneg_left (hR' w hw) (by positivity))
    change Φ w + κ * creaseBCost b v h a w < 1
    linarith [mul_le_mul_of_nonneg_left hcost hκ.le]
  have hΦJ {a : ℝ} (w : Ambient d) : Φ w ≤ J a w :=
    le_add_of_nonneg_right (mul_nonneg hκ.le (creaseB_cost_nonneg b v h a w))
  have houtP : {w | Φ w ≤ 1} ⊆ O := by rwa [← hS]
  have hJStrict (a : ℝ) : StrictConvexOn ℝ Set.univ (J a) :=
    creaseB_level_strict (hStrong.strictConvexOn (by positivity)) b v h hκ.le a
  have hKExist : ∀ a : ℝ, ∃ K : SymmetricBody d, 0 ≤ a →
      (K.1 : Set (Ambient d)) = {w | J a w ≤ 1} ∧
      StrictConvex ℝ (K.1 : Set (Ambient d)) ∧ {w | J a w < 1} ⊆ interior (K.1 : Set (Ambient d)) := by
    intro a
    by_cases ha : 0 ≤ a
    · have h0I : (0 : Ambient d) ∈ I := hρI (Metric.mem_closedBall_self hρ.le)
      have h0 := hJK ha h0I
      obtain ⟨K,hKe,hKs,hKi⟩ := creaseB_sublevel
        (creaseB_level_continuous hΦ.continuous b v h κ a) (hJStrict a)
        (creaseB_level_even hEven b v h κ a) h0 (L.1.isCompact.smul (1+η))
        (fun _ hw ↦ houtP ((hΦJ _).trans hw))
      exact ⟨K,fun _ ↦ ⟨hKe,hKs,hKi⟩⟩
    · exact ⟨L,fun hh ↦ (ha hh).elim⟩
  choose K hK using hKExist
  obtain ⟨δ,hδ,hDδ⟩ := creaseB_derivative_near hΦ b v (p := P) hκ hVert' hHoriz'
  let τ := min (δ/4) (ρ/4)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : τ ≤ δ/4 := min_le_left _ _
  have hτρ : τ ≤ ρ/4 := min_le_right _ _
  obtain ⟨aτ,haτ,hroot⟩ := creaseB_positive_roots_near ell k hk ε hε b v h hv κ hb₀ hp hτ
  let a₀ := min aτ τ
  have ha₀ : 0 < a₀ := lt_min haτ hτ
  have hRootExist : ∀ (a : ℝ) (i : Fin 3), ∃ z : ℝ, 0 < a → a < a₀ →
      0 < z ∧ J a (creaseSectionPoint b v h a i z) = 1 ∧ |z-b₀| < τ := by
    intro a i
    by_cases ha : 0 < a ∧ a < a₀
    · obtain ⟨z,hz,he,hclose⟩ := hroot a ha.1.le (ha.2.trans_le (min_le_left _ _)) i
      exact ⟨z,fun _ _ ↦ ⟨hz,he,hclose⟩⟩
    · exact ⟨0,fun hl hu ↦ (ha ⟨hl,hu⟩).elim⟩
  choose zUpper hUpper using hRootExist
  let zLower (a : ℝ) (i : Fin 3) := -zUpper a (creaseOppositeSection i)
  have htip {a : ℝ} (ha : 0 < a) (ha' : a < a₀) (i : Fin 3) :
      dist (creaseSectionPoint b v h a i (zUpper a i)) P < δ ∧
      dist (creaseSectionPoint b v h a i (zUpper a i)) P < ρ := by
    have hh := creaseB_section_distance b v h ha.le i (zUpper a i) b₀
    have H := hUpper a i ha ha'
    have hta : a < τ := ha'.trans_le (min_le_right _ _)
    exact ⟨by linarith [hh,H.2.2],by linarith [hh,H.2.2]⟩
  have h0J {a : ℝ} (ha : 0 < a) (ha' : a < a₀) (i : Fin 3) :
      J a (creaseSectionPoint b v h a i 0) < 1 := by
    apply hJK ha.le
    apply hρI
    rw [Metric.mem_closedBall,dist_zero_right,creaseSectionPoint,zero_smul,add_zero,
      norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one]
    have hta : a < τ := ha'.trans_le (min_le_right _ _)
    linarith [creaseB_abs_offset ha.le i]
  have hbsect {a : ℝ} (ha : 0 < a) : J a (creaseSectionPoint b v h a 0 b₀) = 1 := by
    have hz : creaseTipOffset a 0 = 0 := by simp [creaseTipOffset]
    rw [show J a = creaseLevel Φ b v h κ a from rfl, creaseB_section_level Φ b v h hv κ ha.le,
      creaseSectionPoint, hz,zero_smul,zero_add,abs_zero,mul_zero,add_zero]
    exact hp'
  have hcentral {a : ℝ} (ha : 0 < a) (ha' : a < a₀) : zUpper a 0 = b₀ := by
    have hg := creaseB_line_strict (hJStrict a) b v h hv a 0
    have h0 := h0J ha ha' 0
    have hu := hUpper a 0 ha ha'
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have hx := creaseB_lt_between hg ⟨hu.1,hlt⟩ h0.le (hbsect ha).le
      exact (ne_of_lt hx) hu.2.1
    · have hx := creaseB_lt_between hg ⟨hb₀,hlt⟩ h0.le hu.2.1.le
      exact (ne_of_lt hx) (hbsect ha)
  have hSections {a : ℝ} (ha : 0 < a) (ha' : a < a₀) :
      CreasedSixTipSections Φ b v h κ a (K a) (zLower a) (zUpper a) := by
    obtain ⟨hKe,hKs,hKi⟩ := hK a ha.le
    have hPair : creaseSectionPoint b v h a 0 (zUpper a 0) -
        creaseSectionPoint b v h a 1 (zUpper a 1) ∈ interior ((K a).1 : Set (Ambient d)) := by
      apply hKi
      apply hJK ha.le
      apply hρI
      have hbase : creaseSectionPoint b v h a 0 (zUpper a 0) = P := by
        simp [creaseSectionPoint,creaseTipOffset,hcentral ha ha',P]
      rw [hbase,Metric.mem_closedBall,dist_zero_right,←dist_eq_norm,dist_comm]
      exact (htip ha ha' 1).2.le
    exact creaseB_true_sections (hΦ.differentiable (by simp)) hEven b v h hv hκ ha
      (K a) hKe hKs (hJStrict a) (zUpper a) (h0J ha ha')
      (fun i ↦ ⟨(hUpper a i ha ha').1,(hUpper a i ha ha').2.1⟩)
      (fun i ↦ hDδ _ (htip ha ha' i).1) hPair
  refine ⟨M,ell,k,ε,b,v,h,b₀,κ,ρ,a₀,K,zLower,zUpper,hv,hk,hε,hb₀,hκ,hρ,ha₀,
    hunit,hp,hVert,hHoriz,hρI,?_,?_⟩
  · intro a ha ha'
    obtain ⟨hKe,hKs,hKi⟩ := hK a ha.le
    have hlow : zLower a 0 = -b₀ := by
      change -zUpper a (creaseOppositeSection 0) = -b₀
      rw [show creaseOppositeSection 0 = 0 by decide, hcentral ha ha']
    have hJK' : {w | J a w < 1} ⊆ ((K a).1 : Set (Ambient d)) := hKi.trans interior_subset
    have hKp : ((K a).1 : Set (Ambient d)) ⊆ {w | Φ w ≤ 1} := by
      rw [hKe]
      exact fun w hw ↦ (hΦJ w).trans hw
    refine ⟨hSections ha ha',hlow,hcentral ha ha',hJK ha.le,hJK',hKp,houtP,?_⟩
    intro R hR hbound
    exact symmetricBody_dist_le_of_radial_sandwich L (K a) hη.le hR hbound
      ((hJK ha.le).trans hJK') (hKp.trans houtP)
  · intro δ' hδ'
    obtain ⟨aδ,haδ,hrootδ⟩ := creaseB_positive_roots_near ell k hk ε hε b v h hv κ hb₀ hp hδ'
    refine ⟨aδ,haδ,?_⟩
    intro a ha ha' haδ' i
    have hupperNear (j : Fin 3) : |zUpper a j-b₀| < δ' := by
      obtain ⟨z,hz,he,hnear⟩ := hrootδ a ha.le haδ' j
      rcases ((hSections ha ha').section_level j z).mp he with heq|heq
      · rw [heq] at hz
        exact ((hSections ha ha').lower_negative j).not_gt hz |>.elim
      · simpa [heq] using hnear
    refine ⟨hupperNear i,?_⟩
    change |-zUpper a (creaseOppositeSection i)+b₀| < δ'
    rw [show -zUpper a (creaseOppositeSection i)+b₀ =
      -(zUpper a (creaseOppositeSection i)-b₀) by ring,abs_neg]
    exact hupperNear _

/-- The genuine six-tip geometry in an arbitrary open Hausdorff ball around L,
with explicit polynomial/crease data for later Fourier work. -/
theorem exists_creased_six_tip_body_near {d : ℕ} (hd : 2 ≤ d) (L : SymmetricBody d)
    (r : ℝ) (hr : 0 < r) :
    ∃ (K : SymmetricBody d) (M : ℕ) (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (ε : ℝ)
      (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
      (zLower zUpper : Fin 3 → ℝ),
      0 < k ∧ 0 < ε ∧ ‖b v‖ = 1 ∧ dist K L < r ∧
      CreasedSixTipSections (symmetricStripPolynomial ell k ε) b v h κ a K zLower zUpper := by
  obtain ⟨rL,hrL⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Ambient d)).mp L.1.isCompact.isBounded
  let R := max (1:ℝ) rL
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hbound : ∀ w ∈ (L.1 : Set (Ambient d)), ‖w‖ ≤ R := by
    intro w hw
    have hh := Metric.mem_closedBall.mp (hrL hw)
    rw [dist_zero_right] at hh
    exact hh.trans (le_max_right _ _)
  let η := min (1/2 : ℝ) (r/(2*R))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηR : η*R < r := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (r/(2*R))) hR.le
    have hcalc : r/(2*R)*R = r/2 := by field_simp [hR.ne']
    rw [hcalc] at hh
    exact hh.trans_lt (by linarith)
  obtain ⟨M,ell,k,ε,b,v,h,b₀,κ,ρ,a₀,K,zLower,zUpper,hv,hk,hε,hb,hκ,hρ,ha₀,he,hφ,hVert,hHoriz,hBall,hA,hlim⟩ :=
    exists_creased_six_tip_family hd L η hη hη₁
  let a := a₀/2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < a₀ := by dsimp [a]; linarith
  obtain ⟨hSections,_,_,_,_,_,_,hDist⟩ := hA a ha ha'
  exact ⟨K a,M,ell,k,ε,b,v,h,κ,a,zLower a,zUpper a,hk,hε,he,
    (hDist R hR.le hbound).trans_lt hηR,hSections⟩

end TuranConvex
