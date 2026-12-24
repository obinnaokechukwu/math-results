module
public import TuranConvex.GlobalSign
public import TuranConvex.PlanarWindow
public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open scoped Pointwise RealInnerProductSpace
namespace TuranConvex

private noncomputable def starValue (x : Ambient 2) : ℝ :=
  |x 1| + (x 0)^2 + |x 0| + max 0 (|x 0|-1/4)

private theorem starValue_cont : Continuous starValue := by
  have h₀ := (EuclideanSpace.proj 0 : Ambient 2 →L[ℝ] ℝ).continuous
  have h₁ := (EuclideanSpace.proj 1 : Ambient 2 →L[ℝ] ℝ).continuous
  exact ((h₁.abs.add (h₀.pow 2)).add h₀.abs).add (continuous_const.max (h₀.abs.sub continuous_const))

private theorem star_interior_of_lt {x : Ambient 2} (hx : starValue x < 1) : x ∈ interior planarStarBody :=
  interior_maximal (t := {x | starValue x < 1}) (s := planarStarBody) (fun x h ↦ show starValue x ≤ 1 from le_of_lt (show starValue x < 1 from h))
    (isOpen_lt starValue_cont continuous_const) hx

private theorem star_mid_interior {x : Ambient 2} (hx : starValue ((1/2 : ℝ) • x) < 1) :
    x ∈ interior ((2 : ℝ) • planarStarBody) := by
  rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨(1/2 : ℝ) • x, star_interior_of_lt hx, ?_⟩
  change (2:ℝ) • (1/2:ℝ) • x = x
  rw [smul_smul]; norm_num

private theorem starValue_abs_combo (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*x+b*y| ≤ a*|x|+b*|y| := by
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

private theorem star_inner (p x y : ℝ) (q : ℝ) :
    inner ℝ (planarPoint p q) (planarPoint x y) = p*x+q*y := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, planarPoint]; ring

/-- The literal planar witness satisfies the geometric body hypotheses. -/
theorem planarStarBody_symmetricBody : ∃ K : SymmetricBody 2, (K.1 : Set (Ambient 2)) = planarStarBody := by
  have hc : Convex ℝ planarStarBody := by
    intro u hu v hv a b ha hb hab
    change starValue u ≤ 1 at hu
    change starValue v ≤ 1 at hv
    change starValue (a • u + b • v) ≤ 1
    have h₀ := starValue_abs_combo a b (u 0) (v 0) ha hb
    have h₁ := starValue_abs_combo a b (u 1) (v 1) ha hb
    have hsq : (a*u 0+b*v 0)^2 ≤ a*(u 0)^2+b*(v 0)^2 := by
      have h : a*(u 0)^2+b*(v 0)^2-(a*u 0+b*v 0)^2 = a*b*(u 0-v 0)^2 := by
        linear_combination -(a*(u 0)^2+b*(v 0)^2)*(hab)
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0-v 0))]
    have hmax : max 0 (|a*u 0+b*v 0|-1/4) ≤
        a*(max 0 (|u 0|-1/4))+b*(max 0 (|v 0|-1/4)) := by
      apply max_le
      · positivity
      · linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (|u 0|-1/4)) ha,
          mul_le_mul_of_nonneg_left (le_max_right 0 (|v 0|-1/4)) hb]
    unfold starValue at *
    change |a*u 1+b*v 1|+(a*u 0+b*v 0)^2+|a*u 0+b*v 0|+max 0 (|a*u 0+b*v 0|-1/4) ≤ 1
    linarith [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb]
  have hcl : IsClosed planarStarBody := isClosed_le starValue_cont continuous_const
  have hcom : IsCompact planarStarBody := by
    apply (isCompact_closedBall (0 : Ambient 2) 2).of_isClosed_subset hcl
    intro x hx
    change starValue x ≤ 1 at hx
    unfold starValue at hx
    have hb i : |x i| ≤ 1 := by
      fin_cases i <;> dsimp <;> linarith [abs_nonneg (x 0),abs_nonneg (x 1),sq_nonneg (x 0),le_max_left 0 (|x 0|-1/4)]
    rw [Metric.mem_closedBall,dist_zero_right]
    have hn : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) x]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hs i : (x i)^2 ≤ 1 := by have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hb i); simpa only [sq_abs,one_pow] using h
    nlinarith [hs 0,hs 1]
  have hi : (0 : Ambient 2) ∈ interior planarStarBody := star_interior_of_lt (by norm_num [starValue])
  let B : ConvexBody (Ambient 2) := ⟨planarStarBody,hc,hcom,⟨0,interior_subset hi⟩⟩
  refine ⟨⟨B,?_,⟨0,hi⟩⟩,rfl⟩
  intro x hx
  change starValue x ≤ 1 at hx
  change starValue (-x) ≤ 1
  simpa [starValue] using hx

/-- Every required mixed frequency lies in the open physical support, with the selected short chord. -/
theorem planarStarFrequencies_clearance :
    (∀ i j : Fin 4, i ≠ j → planarStarFrequencies i ≠ planarStarFrequencies j ∧
      planarStarFrequencies i ≠ -planarStarFrequencies j) ∧
    (∀ i j : Fin 4, i ≠ j →
      planarStarFrequencies i + planarStarFrequencies j ∈ interior ((2 : ℝ) • planarStarBody) ∧
      planarStarFrequencies i - planarStarFrequencies j ∈ interior ((2 : ℝ) • planarStarBody)) ∧
    planarStarFrequencies 0 - planarStarFrequencies 1 ∈ interior planarStarBody := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | constructor
    all_goals
      intro he
      have h₀ := congrArg (fun p : Ambient 2 ↦ p 0) he
      have h₁ := congrArg (fun p : Ambient 2 ↦ p 1) he
      first | (norm_num [planarStarFrequencies,planarPoint] at h₀; done) | norm_num [planarStarFrequencies,planarPoint] at h₁
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | constructor <;>
      apply star_mid_interior <;> norm_num [starValue,planarStarFrequencies,planarPoint]
  · apply star_interior_of_lt
    norm_num [starValue,planarStarFrequencies,planarPoint]

/-- The established true Fourier asymptotic has exactly the form required by the generic criterion. -/
theorem planarStar_boundedWindow :
    BoundedWindowModel planarStarBody planarStarFrequencies planarStarAmplitudes
      (fun _ ↦ 0) (planarPoint 0 1) 2 := by
  intro R hR ε hε
  obtain ⟨L0,_,hL0⟩ := planarStarFourier_uniform_window R ε hR.le hε
  filter_upwards [Filter.eventually_ge_atTop L0] with L hL
  intro u hu
  have hco (i : Fin 2) : |u i| ≤ R := (Real.norm_eq_abs (u i)) ▸ (PiLp.norm_apply_le u i).trans hu
  have he : L • planarPoint 0 1 + u = planarPoint (u 0) (L+u 1) := by
    ext i; fin_cases i <;> simp [planarPoint]
  have hfo (s t : ℝ) : angularFourier (bodyIndicator planarStarBody) (planarPoint s t) = planarStarFourier s t := by
    unfold angularFourier planarStarFourier
    congr 1; funext x
    by_cases hx : x ∈ planarStarBody <;> simp [bodyIndicator,hx]
  have hmodel (s t : ℝ) : determinantModel planarStarFrequencies planarStarAmplitudes (fun _ ↦ 0)
      (planarPoint s t) = planarCosineModel s t := by
    simp [determinantModel, determinantPhase, planarStarAmplitudes, planarStarFrequencies,
      Fin.sum_univ_four,star_inner,planarCosineModel]
    congr 2 <;> ring_nf
  rw [he,hfo,hmodel]
  simpa only [Real.rpow_two,Complex.ofReal_pow] using hL0 L (u 0) (u 1) hL (hco 0) (hco 1)

/-- The four boundary points and vertical direction satisfy the remaining literal criterion hypotheses. -/
theorem planarStarFrequencies_boundary_data :
    (∀ i, planarStarFrequencies i ∈ frontier planarStarBody) ∧
    (∀ i, planarStarAmplitudes i ≠ 0) ∧ ‖planarPoint 0 1‖ = 1 := by
  have he : ‖planarPoint 0 1‖ = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (planarPoint 0 1)
    simp [Fin.sum_univ_two,planarPoint] at h
    change ‖planarPoint 0 1‖ = 1 ∨ ‖planarPoint 0 1‖ = -1 at h
    exact h.resolve_right (by linarith [norm_nonneg (planarPoint 0 1)])
  refine ⟨?_,?_,he⟩
  · intro i
    let p := planarStarFrequencies i
    have hval : starValue p = 1 := by
      fin_cases i <;> norm_num [p,starValue,planarStarFrequencies,planarPoint]
    have hy : 0 ≤ p 1 := by fin_cases i <;> norm_num [p,planarStarFrequencies,planarPoint]
    refine ⟨subset_closure (show starValue p ≤ 1 from hval.le),?_⟩
    intro hint
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let v := (ε/2) • planarPoint 0 1
    have hd : dist (p+v) p < ε := by
      rw [dist_eq_norm,add_sub_cancel_left,show ‖v‖=ε/2 by
        change ‖(ε/2) • planarPoint 0 1‖=ε/2
        rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (half_pos hε)]]
      linarith
    have hm := hball hd
    change starValue (p+v) ≤ 1 at hm
    change |p 1+(ε/2)*1|+(p 0+(ε/2)*0)^2+|p 0+(ε/2)*0|+max 0 (|p 0+(ε/2)*0|-1/4) ≤ 1 at hm
    unfold starValue at hval
    rw [abs_of_nonneg hy] at hval
    simp only [mul_one,mul_zero,add_zero,abs_of_nonneg (add_nonneg hy (half_pos hε).le)] at hm
    linarith
  · intro i; fin_cases i <;> norm_num [planarStarAmplitudes]
end TuranConvex
