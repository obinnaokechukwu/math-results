module
public import TuranConvex.ShiftedCorrection
public import TuranConvex.Interface
import all TuranConvex.Interface
import all TuranConvex.ShiftedCorrection
import all TuranConvex.CubicWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped Laplacian RealInnerProductSpace

namespace TuranConvex

private theorem correction_square_isClosed (h : ℝ) : IsClosed (splineWindowSquare h) := by
  have he : splineWindowSquare h = ⋂ i : Fin 2,
      (EuclideanSpace.proj i : Ambient 2 →L[ℝ] ℝ) ⁻¹' Set.Icc (-4 * h) (4 * h) := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter (fun i ↦ isClosed_Icc.preimage
    (EuclideanSpace.proj i : Ambient 2 →L[ℝ] ℝ).continuous)

private theorem correction_square_norm {h : ℝ} (hh : 0 < h) {x : Ambient 2}
    (hx : x ∈ splineWindowSquare h) : ‖x‖ ≤ 8 * h := by
  have har (i : Fin 2) : (x i)^2 ≤ (4*h)^2 := by
    have ha : |x i| ≤ 4*h := abs_le.mpr (by
      have hi := (show ∀ i, x i ∈ Set.Icc (-4 * h) (4 * h) from hx) i
      simpa only [neg_mul] using Set.mem_Icc.mp hi)
    have hs := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 4*h by positivity)).mpr ha
    rwa [sq_abs] at hs
  have hn : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) x]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 8*h by positivity)).mp
  rw [hn]
  nlinarith [har 0, har 1, sq_nonneg h]

/-- A single sufficiently small positive h simultaneously clears all frequencies. -/
theorem exists_planarCorrection_clearance (U : Set (Ambient 2)) (hU : IsOpen U)
    (h0 : (0 : Ambient 2) ∈ U) (q : Ambient 2 →₀ ℂ)
    (hq : (↑q.support : Set (Ambient 2)) ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < ε ∧ PlanarCorrectionClearance U q h := by
  classical
  let S := insert (0 : Ambient 2) q.support
  let T := q.support.erase (0 : Ambient 2)
  let A : Set (Ambient 2) := ⋂ v ∈ S, (fun x ↦ v + x) ⁻¹' U
  let B : Set (Ambient 2) := ⋂ v ∈ T, ({-v} : Set (Ambient 2))ᶜ
  have hA : IsOpen A := isOpen_biInter_finset (fun v _ ↦
    hU.preimage (continuous_const.add continuous_id))
  have hB : IsOpen B := isOpen_biInter_finset (fun _ _ ↦ isClosed_singleton.isOpen_compl)
  have h0A : (0 : Ambient 2) ∈ A := by
    apply Set.mem_iInter₂.mpr
    intro v hv
    have hv' := Finset.mem_insert.mp hv
    change v + 0 ∈ U
    rw [add_zero]
    rcases hv' with rfl | hs
    · exact h0
    · exact hq hs
  have h0B : (0 : Ambient 2) ∈ B := by
    apply Set.mem_iInter₂.mpr
    intro v hv
    change (0 : Ambient 2) ≠ -v
    simpa [eq_comm] using (Finset.mem_erase.mp hv).1
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hA.inter hB) 0 ⟨h0A, h0B⟩
  let h := min r ε / 16
  have hh : 0 < h := by dsimp [h]; positivity
  have hhr : 8*h < r := by
    dsimp [h]
    linarith [min_le_left r ε]
  have hhε : h < ε := by
    dsimp [h]
    linarith [min_le_right r ε]
  have hsub : splineWindowSquare h ⊆ A ∩ B := by
    intro x hx
    apply hs
    rw [Metric.mem_ball, dist_zero_right]
    exact (correction_square_norm hh hx).trans_lt hhr
  refine ⟨h, hh, hhε, ?_, ?_⟩
  · intro v hv x hx
    exact Set.mem_iInter₂.mp (hsub hx).1 v (Finset.mem_insert.mpr hv)
  · intro v hv hv0 hx
    have hn := Set.mem_iInter₂.mp (hsub hx).2 v (Finset.mem_erase.mpr ⟨hv0, hv⟩)
    exact hn (Set.mem_singleton _ )

/-- The actual complex correction has topological support inside the chosen U. -/
theorem planarShiftedCorrection_tsupport_subset (U : Set (Ambient 2)) (h δ : ℝ)
    (hh : 0 < h) (ω : Ambient 2) (q : Ambient 2 →₀ ℂ)
    (hc : PlanarCorrectionClearance U q h) :
    tsupport (planarShiftedCorrection h δ ω q) ⊆ U := by
  classical
  let S := insert (0 : Ambient 2) q.support
  let C : Set (Ambient 2) := ⋃ v ∈ S, (fun x ↦ x - v) ⁻¹' splineWindowSquare h
  have hC : IsClosed C := isClosed_biUnion_finset (fun v _ ↦
    (correction_square_isClosed h).preimage (continuous_id.sub continuous_const))
  have hCU : C ⊆ U := by
    intro x hx
    obtain ⟨v, hv, hvx⟩ := Set.mem_iUnion₂.mp hx
    have hr := hc.1 v (Finset.mem_insert.mp hv) (x - v) hvx
    simpa only [add_comm v (x - v), sub_add_cancel] using hr
  have hin : Function.support (planarShiftedCorrection h δ ω q) ⊆ C := by
    intro x hx
    by_contra hxC
    have hnot (v : Ambient 2) (hv : v ∈ S) : x - v ∉ splineWindowSquare h :=
      fun he ↦ hxC (Set.mem_iUnion₂.mpr ⟨v, hv, he⟩)
    have hx0 : x ∉ splineWindowSquare h := by
      simpa only [sub_zero] using hnot 0 (Finset.mem_insert_self _ _)
    obtain ⟨_, _, hp, hpΔ, _, _⟩ := splineWindowPlane_properties h hh
    have hz {f : Ambient 2 → ℝ} {z : Ambient 2}
        (hs : tsupport f ⊆ splineWindowSquare h) (hn : z ∉ splineWindowSquare h) : f z = 0 :=
      Function.notMem_support.mp (fun hm ↦ hn (hs (subset_tsupport f hm)))
    have hvz (v : Ambient 2) (hv : v ∈ q.support) : splineWindowPlane h (x - v) = 0 :=
      hz hp (hnot v (Finset.mem_insert_of_mem hv))
    apply (Function.mem_support.mp hx)
    unfold planarShiftedCorrection Finsupp.sum
    rw [hz hp hx0, hz hpΔ hx0]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro v hv
    simp [hvz v hv]
  exact (closure_minimal hin hC).trans hCU

/-- Positive constant coefficient permits the exact strict δ choice in dimension two. -/
theorem exists_planarCorrection_delta (h : ℝ) (hh : 0 < h) (q : Ambient 2 →₀ ℂ)
    (hq : 0 < (q 0).re) :
    ∃ δ : ℝ, 0 < δ ∧ δ * (1 + 3 * 2 / (4 * h ^ 2)) < (q 0).re := by
  let a : ℝ := 1 + 3 * 2 / (4 * h ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  let δ := (q 0).re / (2*a)
  refine ⟨δ, by dsimp [δ]; positivity, ?_⟩
  change δ * a < (q 0).re
  calc
    δ * a = (q 0).re / 2 := by
      dsimp [δ]
      field_simp [ha.ne']
    _ < (q 0).re := by linarith

/-- With real q₀, the exact loss D is positive and the actual correction equals −D at zero. -/
theorem planarShiftedCorrection_at_zero (U : Set (Ambient 2)) (h δ : ℝ)
    (hh : 0 < h) (ω : Ambient 2) (q : Ambient 2 →₀ ℂ)
    (hc : PlanarCorrectionClearance U q h) (hq : q 0 = ((q 0).re : ℂ))
    (hd : δ * (1 + 3 * 2 / (4 * h ^ 2)) < (q 0).re) :
    let D : ℝ := splineWindowPlane h 0 * ((q 0).re - δ * (1 + 3 * 2 / (4 * h ^ 2)))
    0 < D ∧ planarShiftedCorrection h δ ω q 0 = -(D : ℂ) := by
  classical
  obtain ⟨_, _, hs, _, hzero, hratio⟩ := splineWindowPlane_properties h hh
  have hp : 0 < splineWindowPlane h 0 := by rw [hzero]; positivity
  have hratio' := (div_eq_iff hp.ne').mp hratio
  have hvz (v : Ambient 2) (hv : v ∈ q.support) (hv0 : v ≠ 0) :
      splineWindowPlane h (0 - v) = 0 :=
    Function.notMem_support.mp (fun hm ↦ hc.2 v hv hv0
      (by simpa only [zero_sub] using hs (subset_tsupport _ hm)))
  have hsum : q.sum (fun v b ↦ b * Complex.exp
      (Complex.I * (inner ℝ (0 - v) ω : ℂ)) * (splineWindowPlane h (0 - v) : ℂ)) =
      q 0 * (splineWindowPlane h 0 : ℂ) := by
    unfold Finsupp.sum
    rw [Finset.sum_eq_single (0 : Ambient 2)]
    · simp
    · intro v hv hv0
      change q v * Complex.exp (Complex.I * (inner ℝ (0 - v) ω : ℂ)) *
        (splineWindowPlane h (0 - v) : ℂ) = 0
      rw [hvz v hv hv0]
      simp
    · intro h0
      simp [Finsupp.notMem_support_iff.mp h0]
  dsimp only
  constructor
  · exact mul_pos hp (sub_pos.mpr hd)
  · rw [planarShiftedCorrection, hsum]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    nth_rw 1 [hq]
    have hreal : δ * (splineWindowPlane h 0 - (Δ (splineWindowPlane h)) 0) -
          (q 0).re * splineWindowPlane h 0 =
        -(splineWindowPlane h 0 * ((q 0).re - δ * (1 + 3 * 2 / (4 * h ^ 2)))) := by
      rw [sub_eq_add_neg (splineWindowPlane h 0), hratio']
      ring
    exact_mod_cast hreal

end TuranConvex
