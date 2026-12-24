module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section
open MeasureTheory
open scoped Laplacian

namespace TuranConvex

private theorem hasDerivAt_posPart_pow (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ k)
      ((k : ℝ) * (max 0 x) ^ (k - 1)) x := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · simp only [max_eq_left hn.le, zero_pow hk1, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hn] with y hy
    simp [max_eq_left (le_of_lt hy), hk0]
  · simp only [max_self, zero_pow hk1, mul_zero]
    have hLeft : HasDerivWithinAt (fun t : ℝ ↦ (max 0 t) ^ k) 0 (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro y hy
      simp [max_eq_left hy, hk0]
    have hp0 : HasDerivAt (fun t : ℝ ↦ t ^ k) 0 0 := by
      simpa [hk1] using hasDerivAt_pow k (0 : ℝ)
    have hRight : HasDerivWithinAt (fun t : ℝ ↦ (max 0 t) ^ k) 0 (Set.Ici 0) 0 := by
      apply hp0.hasDerivWithinAt.congr_of_mem _ le_rfl
      intro y hy
      simp [max_eq_right hy]
    simpa [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hLeft.union hRight
  · simp only [max_eq_right hp.le]
    refine (hasDerivAt_pow k x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with y hy
    simp [max_eq_right (le_of_lt hy)]

private theorem hasDerivAt_splineDifference (k : ℕ) (hk : 2 ≤ k) (h x : ℝ) :
    HasDerivAt (splineDifference k h)
      ((k : ℝ) * splineDifference (k - 1) h x) x := by
  have h1 := (hasDerivAt_posPart_pow k hk (x + 4 * h)).comp x
    ((hasDerivAt_id x).add_const (4 * h))
  have h2 := (hasDerivAt_posPart_pow k hk (x + 2 * h)).comp x
    ((hasDerivAt_id x).add_const (2 * h))
  have h3 := hasDerivAt_posPart_pow k hk x
  have h4 := (hasDerivAt_posPart_pow k hk (x - 2 * h)).comp x
    ((hasDerivAt_id x).sub_const (2 * h))
  have h5 := (hasDerivAt_posPart_pow k hk (x - 4 * h)).comp x
    ((hasDerivAt_id x).sub_const (4 * h))
  convert ((h1.sub (h2.const_mul 4)).add (h3.const_mul 6)).sub
    (h4.const_mul 4) |>.add h5 using 1
  · funext y
    rfl
  · simp only [splineDifference, mul_one]
    ring

/-- Differentiating the cubic gives the normalized quadratic difference, including at the knots. -/
theorem splineWindowOne_hasDerivAt (h x : ℝ) :
    HasDerivAt (splineWindowOne h) (splineDifference 2 h x / (32 * h ^ 4)) x := by
  have hx := (hasDerivAt_splineDifference 3 (by decide) h x).div_const (96 * h ^ 4)
  convert hx using 1
  · rfl
  · norm_num
    ring

/-- The true second derivative is the linear difference, including at the knots. -/
theorem splineWindowOne_hasDerivAt_deriv (h x : ℝ) :
    HasDerivAt (deriv (splineWindowOne h)) (splineDifference 1 h x / (16 * h ^ 4)) x := by
  have hfun : deriv (splineWindowOne h) = fun y ↦ splineDifference 2 h y / (32 * h ^ 4) :=
    funext fun y ↦ (splineWindowOne_hasDerivAt h y).deriv
  rw [hfun]
  have hx := (hasDerivAt_splineDifference 2 (by decide) h x).div_const (32 * h ^ 4)
  convert hx using 1
  norm_num
  ring

private theorem splineDifference_continuous (k : ℕ) (h : ℝ) :
    Continuous (splineDifference k h) := by
  unfold splineDifference
  fun_prop

private theorem splineDifference_zero_of_outside (k : ℕ) (hk : k = 1 ∨ k = 3)
    (h : ℝ) (hh : 0 < h) (x : ℝ) (hx : x ∉ Set.Icc (-4 * h) (4 * h)) :
    splineDifference k h x = 0 := by
  by_cases hleft : x < -4 * h
  · have h1 : x + 4 * h ≤ 0 := by linarith
    have h2 : x + 2 * h ≤ 0 := by linarith
    have h3 : x ≤ 0 := by linarith
    have h4 : x - 2 * h ≤ 0 := by linarith
    have h5 : x - 4 * h ≤ 0 := by linarith
    rcases hk with rfl | rfl <;>
      simp [splineDifference, max_eq_left h1, max_eq_left h2, max_eq_left h3,
        max_eq_left h4, max_eq_left h5]
  · have ht : 4 * h < x := by
      by_contra! hn
      exact hx ⟨le_of_not_gt hleft, hn⟩
    have h1 : 0 ≤ x + 4 * h := by linarith
    have h2 : 0 ≤ x + 2 * h := by linarith
    have h3 : 0 ≤ x := by linarith
    have h4 : 0 ≤ x - 2 * h := by linarith
    have h5 : 0 ≤ x - 4 * h := by linarith
    rcases hk with rfl | rfl <;>
      simp only [splineDifference, max_eq_right h1, max_eq_right h2,
        max_eq_right h3, max_eq_right h4, max_eq_right h5] <;> ring

private theorem splineWindowOne_second (h x : ℝ) :
    deriv (deriv (splineWindowOne h)) x = splineDifference 1 h x / (16 * h ^ 4) :=
  (splineWindowOne_hasDerivAt_deriv h x).deriv

private theorem splineWindowOne_contDiff (h : ℝ) : ContDiff ℝ 2 (splineWindowOne h) := by
  have hdiff : Differentiable ℝ (splineWindowOne h) :=
    fun x ↦ (splineWindowOne_hasDerivAt h x).differentiableAt
  have hdiff' : Differentiable ℝ (deriv (splineWindowOne h)) :=
    fun x ↦ (splineWindowOne_hasDerivAt_deriv h x).differentiableAt
  have hcont : Continuous (deriv (deriv (splineWindowOne h))) := by
    rw [funext (splineWindowOne_second h)]
    exact (splineDifference_continuous 1 h).div_const _
  have hC1 := contDiff_one_iff_deriv.mpr ⟨hdiff', hcont⟩
  exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by intro h; norm_num at h, hC1⟩

/-- Scalar regularity, closed supports and exact value/curvature at the origin. -/
theorem splineWindowOne_properties (h : ℝ) (hh : 0 < h) :
    ContDiff ℝ 2 (splineWindowOne h) ∧
      tsupport (splineWindowOne h) ⊆ Set.Icc (-4 * h) (4 * h) ∧
      tsupport (deriv (deriv (splineWindowOne h))) ⊆ Set.Icc (-4 * h) (4 * h) ∧
      splineWindowOne h 0 = 1 / (3 * h) ∧
      -(deriv (deriv (splineWindowOne h)) 0) = 1 / (4 * h ^ 3) := by
  refine ⟨splineWindowOne_contDiff h, ?_, ?_, ?_, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    apply Function.support_subset_iff'.mpr
    intro x hx
    simp [splineWindowOne, splineDifference_zero_of_outside 3 (Or.inr rfl) h hh x hx]
  · apply closure_minimal _ isClosed_Icc
    apply Function.support_subset_iff'.mpr
    intro x hx
    rw [splineWindowOne_second, splineDifference_zero_of_outside 1 (Or.inl rfl) h hh x hx, zero_div]
  · unfold splineWindowOne
    simp [splineDifference, max_eq_right (by positivity : 0 ≤ 4 * h),
      max_eq_right (by positivity : 0 ≤ 2 * h),
      max_eq_left (by linarith : -(2 * h) ≤ 0), max_eq_left (by linarith : -(4 * h) ≤ 0)]
    field_simp [ne_of_gt hh]
    ring
  · rw [splineWindowOne_second]
    simp [splineDifference, max_eq_right (by positivity : 0 ≤ 4 * h),
      max_eq_right (by positivity : 0 ≤ 2 * h),
      max_eq_left (by linarith : -(2 * h) ≤ 0), max_eq_left (by linarith : -(4 * h) ≤ 0)]
    field_simp [ne_of_gt hh]
    ring

private theorem splineConvolution_box_avg (f : ℝ → ℝ) (h x : ℝ) (hh : 0 < h) :
    splineConvolution f (splineBox h) x =
      (∫ y in (x - h)..(x + h), f y) / (2 * h) := by
  unfold splineConvolution splineBox
  have hv : (fun y : ℝ ↦ f (x - y) *
      (Set.Icc (-h) h).indicator (fun _ : ℝ ↦ 1 / (2 * h)) y) =
      (Set.Icc (-h) h).indicator (fun y : ℝ ↦ f (x - y) * (1 / (2 * h))) := by
    funext y
    by_cases hy : y ∈ Set.Icc (-h) h <;> simp [hy]
  rw [hv, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (f := f)]
  simp [div_eq_mul_inv]

private noncomputable def splineTriangle (h x : ℝ) : ℝ :=
  (max 0 (x + 2 * h) - 2 * max 0 x + max 0 (x - 2 * h)) / (4 * h ^ 2)

private noncomputable def splineQuadratic (h x : ℝ) : ℝ :=
  ((max 0 (x + 3 * h)) ^ 2 - 3 * (max 0 (x + h)) ^ 2 +
    3 * (max 0 (x - h)) ^ 2 - (max 0 (x - 3 * h)) ^ 2) / (16 * h ^ 3)

private theorem splineTriangle_num (h x : ℝ) (hh : 0 < h) :
    max 0 (x + 2 * h) - 2 * max 0 x + max 0 (x - 2 * h) = max 0 (2 * h - |x|) := by
  by_cases hsign : 0 ≤ x
  · rw [abs_of_nonneg hsign, max_eq_right hsign, max_eq_right (by linarith : 0 ≤ x + 2 * h)]
    by_cases hx : x ≤ 2 * h
    · rw [max_eq_left (by linarith : x - 2 * h ≤ 0), max_eq_right (by linarith : 0 ≤ 2 * h - x)]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ x - 2 * h), max_eq_left (by linarith : 2 * h - x ≤ 0)]
      ring
  · rw [abs_of_nonpos (by linarith : x ≤ 0), max_eq_left (by linarith : x ≤ 0),
      max_eq_left (by linarith : x - 2 * h ≤ 0)]
    rw [show 2 * h - -x = x + 2 * h by ring]
    ring

private theorem splineConvolution_box_box (h : ℝ) (hh : 0 < h) :
    splineConvolution (splineBox h) (splineBox h) = splineTriangle h := by
  funext x
  let S := Set.Icc (max (-h) (x - h)) (min h (x + h))
  have hmem (y : ℝ) : y ∈ S ↔ y ∈ Set.Icc (-h) h ∧ x - y ∈ Set.Icc (-h) h := by
    simp only [S, Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  have hv : (fun y : ℝ ↦ splineBox h (x - y) * splineBox h y) =
      S.indicator (fun _ ↦ ((1 : ℝ) / (2 * h)) ^ 2) := by
    funext y
    by_cases h1 : y ∈ Set.Icc (-h) h <;> by_cases h2 : x - y ∈ Set.Icc (-h) h <;>
      simp [splineBox, hmem, h1, h2, pow_two]
  unfold splineConvolution
  rw [hv, integral_indicator_const _ (show MeasurableSet S from measurableSet_Icc)]
  unfold splineTriangle
  rw [splineTriangle_num h x hh]
  change volume.real S * (1 / (2 * h)) ^ 2 = _
  unfold S
  rw [Real.volume_real_Icc]
  have he : min h (x + h) - max (-h) (x - h) = 2 * h - |x| := by
    by_cases hx : 0 ≤ x
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hx]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      ring
  rw [he, max_comm (2 * h - |x|) 0]
  field_simp [ne_of_gt hh]
  ring

private theorem shifted_posPart_deriv (k : ℕ) (hk : 2 ≤ k) (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 (t + a) ^ k)
      ((k : ℝ) * max 0 (x + a) ^ (k - 1)) x := by
  convert (hasDerivAt_posPart_pow k hk (x + a)).comp x ((hasDerivAt_id x).add_const a) using 1
  · funext y
    rfl
  · simp

private noncomputable def splineTrianglePrimitive (h x : ℝ) : ℝ :=
  ((max 0 (x + 2 * h)) ^ 2 - 2 * (max 0 x) ^ 2 +
    (max 0 (x - 2 * h)) ^ 2) / (8 * h ^ 2)

private theorem splineTrianglePrimitive_deriv (h x : ℝ) :
    HasDerivAt (splineTrianglePrimitive h) (splineTriangle h x) x := by
  have h1 := shifted_posPart_deriv 2 (by decide) (2 * h) x
  have h2 := hasDerivAt_posPart_pow 2 (by decide) x
  have h3 := shifted_posPart_deriv 2 (by decide) (-(2 * h)) x
  convert ((h1.sub (h2.const_mul 2)).add h3).div_const (8 * h ^ 2) using 1
  · funext y
    simp [splineTrianglePrimitive, sub_eq_add_neg]
  · unfold splineTriangle
    norm_num [sub_eq_add_neg]
    ring

private theorem splineConvolution_triangle_box (h : ℝ) (hh : 0 < h) :
    splineConvolution (splineTriangle h) (splineBox h) = splineQuadratic h := by
  funext x
  rw [splineConvolution_box_avg _ h x hh]
  have hint : Continuous (splineTriangle h) := by unfold splineTriangle; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ splineTrianglePrimitive_deriv h y) (hint.intervalIntegrable _ _)]
  unfold splineTrianglePrimitive splineQuadratic
  rw [show x + h + 2 * h = x + 3 * h by ring,
    show x + h - 2 * h = x - h by ring,
    show x - h + 2 * h = x + h by ring,
    show x - h - 2 * h = x - 3 * h by ring]
  ring

private noncomputable def splineQuadraticPrimitive (h x : ℝ) : ℝ :=
  ((max 0 (x + 3 * h)) ^ 3 - 3 * (max 0 (x + h)) ^ 3 +
    3 * (max 0 (x - h)) ^ 3 - (max 0 (x - 3 * h)) ^ 3) / (48 * h ^ 3)

private theorem splineQuadraticPrimitive_deriv (h x : ℝ) :
    HasDerivAt (splineQuadraticPrimitive h) (splineQuadratic h x) x := by
  have h1 := shifted_posPart_deriv 3 (by decide) (3 * h) x
  have h2 := shifted_posPart_deriv 3 (by decide) h x
  have h3 := shifted_posPart_deriv 3 (by decide) (-h) x
  have h4 := shifted_posPart_deriv 3 (by decide) (-(3 * h)) x
  convert (((h1.sub (h2.const_mul 3)).add (h3.const_mul 3)).sub h4).div_const
    (48 * h ^ 3) using 1
  · funext y
    simp [splineQuadraticPrimitive, sub_eq_add_neg]
  · unfold splineQuadratic
    norm_num [sub_eq_add_neg]
    ring

/-- The explicit cubic represents exactly the fourfold box convolution. -/
theorem splineWindowOne_eq_convolution (h : ℝ) (hh : 0 < h) :
    splineWindowOne h =
      splineConvolution (splineConvolution (splineConvolution (splineBox h) (splineBox h))
        (splineBox h)) (splineBox h) := by
  rw [splineConvolution_box_box h hh, splineConvolution_triangle_box h hh]
  funext x
  rw [splineConvolution_box_avg _ h x hh]
  have hint : Continuous (splineQuadratic h) := by unfold splineQuadratic; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ splineQuadraticPrimitive_deriv h y) (hint.intervalIntegrable _ _)]
  unfold splineWindowOne splineDifference splineQuadraticPrimitive
  rw [show x + h + 3 * h = x + 4 * h by ring,
    show x + h + h = x + 2 * h by ring,
    show x + h - h = x by ring,
    show x + h - 3 * h = x - 2 * h by ring,
    show x - h + 3 * h = x + 2 * h by ring,
    show x - h + h = x by ring,
    show x - h - h = x - 2 * h by ring,
    show x - h - 3 * h = x - 4 * h by ring]
  ring

private theorem splineWindowPlane_contDiff (h : ℝ) : ContDiff ℝ 2 (splineWindowPlane h) := by
  have hcoord (i : Fin 2) : ContDiff ℝ 2 (fun x : Ambient 2 ↦ x i) :=
    (EuclideanSpace.proj i : Ambient 2 →L[ℝ] ℝ).contDiff
  exact ((splineWindowOne_contDiff h).comp (hcoord 0)).mul
    ((splineWindowOne_contDiff h).comp (hcoord 1))

private theorem secondLineDeriv (f : Ambient 2 → ℝ) (hf : ContDiff ℝ 2 f) (x v : Ambient 2) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • v)) 0 =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  let L : ℝ →L[ℝ] Ambient 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let g : Ambient 2 → ℝ := fun y ↦ f (x + y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  have hcomp := L.iteratedFDeriv_comp_right hg (0 : ℝ) (i := 2) le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ 2 (g ∘ L) 0 (fun _ ↦ 1) = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hLv (t : ℝ) : L t = t • v := rfl
  simp only [hLv, zero_smul, one_smul]
  unfold g
  rw [iteratedFDeriv_comp_add_left, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The genuine planar Laplacian acts on each coordinate factor in the tensor sum. -/
theorem splineWindowPlane_laplacian (h : ℝ) (x : Ambient 2) :
    (Δ (splineWindowPlane h)) x =
      deriv (deriv (splineWindowOne h)) (x 0) * splineWindowOne h (x 1) +
        splineWindowOne h (x 0) * deriv (deriv (splineWindowOne h)) (x 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h0 : (fun t : ℝ ↦ splineWindowPlane h (x + t • e 0)) =
      fun t : ℝ ↦ splineWindowOne h (x 0 + t) * splineWindowOne h (x 1) := by
    funext t
    simp [splineWindowPlane, e, EuclideanSpace.basisFun_apply]
  have h1 : (fun t : ℝ ↦ splineWindowPlane h (x + t • e 1)) =
      fun t : ℝ ↦ splineWindowOne h (x 0) * splineWindowOne h (x 1 + t) := by
    funext t
    simp [splineWindowPlane, e, EuclideanSpace.basisFun_apply]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (splineWindowPlane h) e]
  simp only [Fin.sum_univ_two]
  rw [← secondLineDeriv _ (splineWindowPlane_contDiff h) x (e 0),
    ← secondLineDeriv _ (splineWindowPlane_contDiff h) x (e 1), h0, h1,
    iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_add]
  simp [iteratedDeriv_succ]

/-- Geometry and normalization in the actual Euclidean planar competitor. -/
theorem splineWindowPlane_properties (h : ℝ) (hh : 0 < h) :
    ContDiff ℝ 2 (splineWindowPlane h) ∧
      Continuous (Δ (splineWindowPlane h)) ∧
      tsupport (splineWindowPlane h) ⊆ splineWindowSquare h ∧
      tsupport (Δ (splineWindowPlane h)) ⊆ splineWindowSquare h ∧
      splineWindowPlane h 0 = (1 / (3 * h)) ^ 2 ∧
      -(Δ (splineWindowPlane h)) 0 / splineWindowPlane h 0 = 3 * 2 / (4 * h ^ 2) := by
  obtain ⟨hc, hs, hs'', hz, hz''⟩ := splineWindowOne_properties h hh
  have hdiff : Continuous (deriv (deriv (splineWindowOne h))) := by
    rw [funext (splineWindowOne_second h)]
    exact (splineDifference_continuous 1 h).div_const _
  have hcoord (i : Fin 2) : Continuous (fun x : Ambient 2 ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  have hclosed : IsClosed (splineWindowSquare h) := by
    have hset : splineWindowSquare h =
        ⋂ i : Fin 2, (fun x : Ambient 2 ↦ x i) ⁻¹' Set.Icc (-4 * h) (4 * h) := by
      ext x
      simp [splineWindowSquare]
    rw [hset]
    exact isClosed_iInter (fun i ↦ isClosed_Icc.preimage (hcoord i))
  have hvanish (f : ℝ → ℝ) (hsub : tsupport f ⊆ Set.Icc (-4 * h) (4 * h))
      {y : ℝ} (hy : y ∉ Set.Icc (-4 * h) (4 * h)) : f y = 0 := by
    by_contra he
    exact hy (hsub (subset_closure (Function.mem_support.mpr he)))
  have hlap := funext (splineWindowPlane_laplacian h)
  refine ⟨splineWindowPlane_contDiff h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlap]
    exact ((hdiff.comp (hcoord 0)).mul (hc.continuous.comp (hcoord 1))).add
      ((hc.continuous.comp (hcoord 0)).mul (hdiff.comp (hcoord 1)))
  · apply closure_minimal _ hclosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hi : ∃ i : Fin 2, x i ∉ Set.Icc (-4 * h) (4 * h) := by
      by_contra hnone
      apply hx
      intro i
      by_contra hi
      exact hnone ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hi
    fin_cases i
    · change x 0 ∉ Set.Icc (-4 * h) (4 * h) at hi
      simp [splineWindowPlane, hvanish (splineWindowOne h) hs hi]
    · change x 1 ∉ Set.Icc (-4 * h) (4 * h) at hi
      simp [splineWindowPlane, hvanish (splineWindowOne h) hs hi]
  · apply closure_minimal _ hclosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hi : ∃ i : Fin 2, x i ∉ Set.Icc (-4 * h) (4 * h) := by
      by_contra hnone
      apply hx
      intro i
      by_contra hi
      exact hnone ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hi
    rw [splineWindowPlane_laplacian]
    fin_cases i
    · change x 0 ∉ Set.Icc (-4 * h) (4 * h) at hi
      simp [hvanish (splineWindowOne h) hs hi, hvanish (deriv (deriv (splineWindowOne h))) hs'' hi]
    · change x 1 ∉ Set.Icc (-4 * h) (4 * h) at hi
      simp [hvanish (splineWindowOne h) hs hi, hvanish (deriv (deriv (splineWindowOne h))) hs'' hi]
  · simp [splineWindowPlane, hz, pow_two]
  · have hz₂ : deriv (deriv (splineWindowOne h)) 0 = -(1 / (4 * h ^ 3)) := by linarith
    rw [splineWindowPlane_laplacian, splineWindowPlane]
    simp [hz, hz₂]
    field_simp [ne_of_gt hh]
    ring

end TuranConvex
