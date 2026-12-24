module

public import TuranConvex.ActualPolarUpper
import TuranConvex.PolarBallMoments
import all TuranConvex.Interface
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Equality on genuine centered ellipsoids and the global polar-defect volume-product bound. -/

public section

open MeasureTheory
open scoped Pointwise

namespace TuranConvex

private theorem polarEllipsoid_support_max {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (y : Ambient d) :
    IsGreatest ((fun x : Ambient d ↦ inner ℝ x y) ''
      ((fun x ↦ L x) '' polarUnitBall d))
      ‖L.toLinearMap.adjoint y‖ := by
  let z := L.toLinearMap.adjoint y
  change IsGreatest _ ‖z‖
  have he (x : Ambient d) : inner ℝ (L x) y = inner ℝ x z :=
    (LinearMap.adjoint_inner_right L.toLinearMap x y).symm
  refine ⟨?_,?_⟩
  · by_cases hz : z = 0
    · refine ⟨L 0, ⟨0, by simp [polarUnitBall], rfl⟩, ?_⟩
      change inner ℝ (L 0) y = ‖z‖
      simp [hz]
    have hzN : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let x : Ambient d := ‖z‖⁻¹ • z
    have hx : ‖x‖ = 1 := by
      simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzN),
        inv_mul_cancel₀ hzN.ne']
    refine ⟨L x, ⟨x, by simpa [polarUnitBall, Metric.mem_closedBall, dist_zero_right] using hx.le, rfl⟩, ?_⟩
    change inner ℝ (L x) y = ‖z‖
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hzN.ne']
  · rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    change inner ℝ (L x) y ≤ ‖z‖
    have hxN : ‖x‖ ≤ 1 := by simpa [polarUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
    rw [he]
    exact (real_inner_le_norm x z).trans (mul_le_of_le_one_left (norm_nonneg _) hxN)

/-- The actual polar of a linear image of the closed ball is the inverse-adjoint image. -/
theorem euclideanPolarBody_eq_adjoint_inverse_image {d : ℕ} (K : SymmetricBody d)
    (L : Ambient d ≃ₗ[ℝ] Ambient d)
    (hK : (K.val : Set (Ambient d)) = (fun x ↦ L x) '' polarUnitBall d) :
    euclideanPolarBody K =
      (fun x : Ambient d ↦ L.symm.toLinearMap.adjoint x) '' polarUnitBall d := by
  let F := L.toLinearMap
  let G := L.symm.toLinearMap
  have hFG : F.comp G = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hGF : G.comp F = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hInvLeft : G.adjoint.comp F.adjoint = LinearMap.id := by
    rw [← LinearMap.adjoint_comp, hFG, LinearMap.adjoint_id]
  have hInvRight : F.adjoint.comp G.adjoint = LinearMap.id := by
    rw [← LinearMap.adjoint_comp, hGF, LinearMap.adjoint_id]
  have hs (y : Ambient d) : convexBodySupport K y = ‖F.adjoint y‖ := by
    unfold convexBodySupport
    rw [hK]
    exact (polarEllipsoid_support_max L y).csSup_eq
  ext y
  change convexBodySupport K y ≤ 1 ↔ y ∈ (fun x ↦ G.adjoint x) '' polarUnitBall d
  rw [hs]
  constructor
  · intro hy
    have hB : F.adjoint y ∈ polarUnitBall d := by
      simpa [polarUnitBall, Metric.mem_closedBall, dist_zero_right] using hy
    exact ⟨F.adjoint y,hB,DFunLike.congr_fun hInvLeft y⟩
  · rintro ⟨x,hx,rfl⟩
    have he : F.adjoint (G.adjoint x) = x := DFunLike.congr_fun hInvRight x
    rw [he]
    simpa [polarUnitBall, Metric.mem_closedBall, dist_zero_right] using hx


private theorem polarVolume_det_adjoint {d : ℕ} (A : Ambient d →ₗ[ℝ] Ambient d) :
    LinearMap.det A.adjoint = LinearMap.det A := by
  let C := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← LinearMap.det_toMatrix C.toBasis A.adjoint, LinearMap.toMatrix_adjoint C C,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose, LinearMap.det_toMatrix]

/-- The ordinary Haar volume product of a centered ellipsoid equals that of the ball. -/
theorem polar_volume_product_of_centeredEllipsoid {d : ℕ} (K : SymmetricBody d)
    (hK : IsCenteredEllipsoid K) :
    let S := (K.val : Set (Ambient d))
    let V := (volume : Measure (Ambient d)).real (euclideanPolarBody K)
    (volume S).toReal * V = (polarUnitBallVolume d)^2 := by
  obtain ⟨L,hL⟩ := hK
  have hPolar := euclideanPolarBody_eq_adjoint_inverse_image K L hL
  change (volume : Measure (Ambient d)).real (K.val : Set (Ambient d)) *
    (volume : Measure (Ambient d)).real (euclideanPolarBody K) = (polarUnitBallVolume d)^2
  rw [hPolar, hL]
  change (volume : Measure (Ambient d)).real (L.toLinearMap '' polarUnitBall d) *
    (volume : Measure (Ambient d)).real (L.symm.toLinearMap.adjoint '' polarUnitBall d) =
      (polarUnitBallVolume d)^2
  simp only [Measure.real, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), polarVolume_det_adjoint]
  have hDet : |LinearMap.det L.toLinearMap| * |LinearMap.det L.symm.toLinearMap| = 1 := by
    simpa only [abs_mul, abs_one] using congrArg abs (LinearEquiv.det_mul_det_symm L)
  calc
    _ = (|LinearMap.det L.toLinearMap| * |LinearMap.det L.symm.toLinearMap|) *
        (polarUnitBallVolume d)^2 := by
      unfold polarUnitBallVolume Measure.real
      ring
    _ = _ := by rw [hDet, one_mul]


private theorem polarVolume_real_pos {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    0 < (volume : Measure (Ambient d)).real (euclideanPolarBody K) := by
  let ω := polarRayWeight (fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d))
  have hω : 0 < ω.real Set.univ := polarBodyRayWeight_mass_pos hd K
  have hV := (integral_polarRayWeight_one_eq_polarVolume_div hd K).2.2
  change (∫ _ : polarUnitSphere d, (1 : ℝ) ∂ω) =
    (volume : Measure (Ambient d)).real (euclideanPolarBody K) / polarUnitBallVolume d at hV
  rw [integral_const, smul_eq_mul, mul_one] at hV
  rw [hV] at hω
  exact (div_pos_iff_of_pos_right (probHaar_normalizations hd).1).mp hω

/-- Centered ellipsoids attain both of the actual Turán polar-volume bounds. -/
theorem turan_polar_volume_bounds_eq_of_centeredEllipsoid {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) (hK : IsCenteredEllipsoid K) :
    let S := (K.val : Set (Ambient d))
    let T := turanConstant ((2 : ℝ) • S)
    let b := polarUnitBallVolume d
    (volume S).toReal = T ∧
      T = b^2 / (((volume : Measure (Ambient d)).real (euclideanPolarBody K)) *
        (1 + polarDelta K)) := by
  let S := (K.val : Set (Ambient d))
  let T := turanConstant ((2 : ℝ) • S)
  let b := polarUnitBallVolume d
  let V := (volume : Measure (Ambient d)).real (euclideanPolarBody K)
  change (volume S).toReal = T ∧ T = b^2 / (V * (1 + polarDelta K))
  have hDelta := (polarDelta_eq_zero_iff_centeredEllipsoid hd K).mpr hK
  have hV : 0 < V := polarVolume_real_pos hd K
  have hp : (volume S).toReal * V = b^2 := polar_volume_product_of_centeredEllipsoid K hK
  have hq : (volume S).toReal = b^2 / (V * (1 + polarDelta K)) := by
    rw [hDelta, add_zero, mul_one]
    exact (eq_div_iff hV.ne').mpr hp
  have hh : (volume S).toReal ≤ T ∧ T ≤ b^2 / (V * (1 + polarDelta K)) :=
    turan_polar_volume_bounds hd K
  exact ⟨le_antisymm hh.1 (hh.2.trans_eq hq.symm), le_antisymm hh.2 (hq.symm.le.trans hh.1)⟩

/-- The manuscript's global, explicit Blaschke–Santaló deficit. -/
theorem santalo_deficit_with_polarDelta {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    let S := (K.val : Set (Ambient d))
    let P := (volume S).toReal *
      (volume : Measure (Ambient d)).real (euclideanPolarBody K)
    P * polarDelta K ≤ (polarUnitBallVolume d)^2 - P := by
  let S := (K.val : Set (Ambient d))
  let V := (volume : Measure (Ambient d)).real (euclideanPolarBody K)
  let b := polarUnitBallVolume d
  let δ := polarDelta K
  change (volume S).toReal * V * δ ≤ b^2 - (volume S).toReal * V
  have hδ : 0 ≤ δ := polarDelta_nonneg hd K
  have hV : 0 < V := polarVolume_real_pos hd K
  have hD : 0 < V * (1 + δ) := mul_pos hV (by linarith)
  obtain ⟨hl,hu⟩ := turan_polar_volume_bounds hd K
  have hle : (volume S).toReal ≤ b^2 / (V * (1 + δ)) := hl.trans hu
  have hp := (le_div_iff₀ hD).mp hle
  rw [mul_add, mul_one, mul_add, ← mul_assoc] at hp
  linarith

end TuranConvex
