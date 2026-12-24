module

public import TuranConvex.PolarCoordinates
public import TuranConvex.PolarPenalty
import TuranConvex.PolarBallMoments
import Mathlib.Analysis.Matrix.Normed
import all TuranConvex.Interface

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The manuscript's normalized polar defect, its variational minimum, and its zero set. -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TuranConvex

private theorem polarBodyRayWeight_finite {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    IsFiniteMeasure (polarRayWeight (fun θ : polarUnitSphere d ↦
      convexBodySupport K (θ : Ambient d))) := by
  exact (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    (integral_polarRayWeight_one_eq_polarVolume_div hd K).2.1

private theorem polarPenalty_nonneg_at {d : ℕ} (hd : 0 < d) (s : ℝ) :
    0 ≤ polarPenalty d s := by
  unfold polarPenalty
  rw [(polarPenalty_isLeast d hd s).csInf_eq]
  have hdR : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hC : 0 ≤ polarPenaltyCoefficient d := by
    unfold polarPenaltyCoefficient
    positivity
  unfold polarPenaltyCost
  exact add_nonneg (mul_nonneg hC (sq_nonneg _)) (mul_nonneg hdR (le_max_left _ _))

/-- The exact normalizing angular mass is strictly positive in positive dimension. -/
theorem polarBodyRayWeight_mass_pos {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    0 < (polarRayWeight (fun θ : polarUnitSphere d ↦
      convexBodySupport K (θ : Ambient d))).real Set.univ := by
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let W := fun θ : polarUnitSphere d ↦ ENNReal.ofReal (((h θ)^d)⁻¹)
  let ω := polarRayWeight h
  change 0 < ω.real Set.univ
  let _ : IsFiniteMeasure ω := polarBodyRayWeight_finite hd K
  have hh : Continuous h := (convexBodySupport_continuous_pos K).1.comp continuous_subtypeVal
  have hpos : ∀ θ, 0 < h θ := (convexBodySupport_continuous_pos K).2
  have hm : Measurable W :=
    ((hh.pow d).inv₀ (fun θ ↦ pow_ne_zero _ (hpos θ).ne')).measurable.ennreal_ofReal
  have hW (θ : polarUnitSphere d) : W θ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (hpos θ) d))).ne'
  have hs : Function.support W = Set.univ := Set.eq_univ_of_forall hW
  have hp : 0 < ω Set.univ := by
    change 0 < (unitSphereHaarProb d).withDensity W Set.univ
    rw [withDensity_apply W MeasurableSet.univ, Measure.restrict_univ]
    apply (lintegral_pos_iff_support hm).2
    rw [hs, (probHaar_normalizations hd).2.2]
    exact zero_lt_one
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

private theorem polarDefectObjective_nonneg {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ polarDefectObjective K A := by
  unfold polarDefectObjective
  exact div_nonneg (integral_nonneg (fun _ ↦ polarPenalty_nonneg_at hd _))
    (polarBodyRayWeight_mass_pos hd K).le

private theorem polarDefectObjective_bddBelow {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    BddBelow (polarDefectObjective K '' {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm}) := by
  use 0
  rintro _ ⟨A, _, rfl⟩
  exact polarDefectObjective_nonneg hd K A

/-- Every feasible symmetric matrix provides an upper bound for the defect infimum. -/
theorem polarDelta_le_objective {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : polarDelta K ≤ polarDefectObjective K A := by
  unfold polarDelta
  exact csInf_le (polarDefectObjective_bddBelow hd K) ⟨A, hA, rfl⟩

/-- The actual normalized defect cannot be negative. -/
theorem polarDelta_nonneg {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    0 ≤ polarDelta K := by
  unfold polarDelta
  refine le_csInf ⟨polarDefectObjective K 0, 0, Matrix.isSymm_zero, rfl⟩ ?_
  rintro _ ⟨A, _, rfl⟩
  exact polarDefectObjective_nonneg hd K A

section

open scoped Matrix.Norms.Elementwise

private abbrev PolarMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private theorem polarPenalty_continuous_atDim {d : ℕ} (hd : 0 < d) :
    Continuous (polarPenalty d) := by
  have he (s : ℝ) : polarPenalty d s =
      polarPenaltyCost d s (max 0 (-s - (d : ℝ) / (2 * polarPenaltyCoefficient d))) := by
    unfold polarPenalty
    exact (polarPenalty_isLeast d hd s).csInf_eq
  change Continuous (fun s ↦ polarPenalty d s)
  simp_rw [he]
  unfold polarPenaltyCost
  fun_prop

private theorem polarPenalty_eq_zero_atDim {d : ℕ} (hd : 0 < d) (s : ℝ) :
    polarPenalty d s = 0 ↔ s = 0 := by
  let C := polarPenaltyCoefficient d
  let y := max 0 (-s - (d : ℝ) / (2 * C))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hC : 0 < C := by dsimp [C, polarPenaltyCoefficient]; positivity
  have hy : 0 ≤ y := le_max_left _ _
  have hs : polarPenalty d s = C * (s + y)^2 + (d : ℝ) * y :=
    (polarPenalty_isLeast d hd s).csInf_eq
  rw [hs]
  constructor
  · intro hz
    have hy₀ : (d : ℝ) * y = 0 := by
      linarith [mul_nonneg hC.le (sq_nonneg (s + y)), mul_nonneg hdR.le hy]
    have hy' : y = 0 := (mul_eq_zero.mp hy₀).resolve_left hdR.ne'
    rw [hy'] at hz
    simp only [add_zero, mul_zero] at hz
    by_contra hs'
    exact (pow_ne_zero 2 hs') ((mul_eq_zero.mp hz).resolve_left hC.ne')
  · intro hs₀
    have hy' : y = 0 := by
      change max 0 (-s - (d : ℝ) / (2 * C)) = 0
      rw [hs₀, neg_zero, zero_sub]
      exact max_eq_left (neg_nonpos.mpr (by positivity))
    simp [hs₀, hy']

private theorem polarPenalty_linear_bound {d : ℕ} (hd : 0 < d) (s : ℝ) :
    (d : ℝ) * |s| - (d : ℝ)^2 / (4 * polarPenaltyCoefficient d) ≤ polarPenalty d s := by
  let C := polarPenaltyCoefficient d
  let y := max 0 (-s - (d : ℝ) / (2 * C))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hC : 0 < C := by dsimp [C, polarPenaltyCoefficient]; positivity
  have hy : 0 ≤ y := le_max_left _ _
  have hs : polarPenalty d s = C * (s + y)^2 + (d : ℝ) * y :=
    (polarPenalty_isLeast d hd s).csInf_eq
  have hsq : C * |s + y|^2 - (d : ℝ) * |s + y| + (d : ℝ)^2 / (4 * C) =
      C * (|s + y| - (d : ℝ) / (2 * C))^2 := by
    field_simp [hC.ne']
    ring
  have hz : (d : ℝ) * |s + y| - (d : ℝ)^2 / (4 * C) ≤ C * (s + y)^2 := by
    rw [sq_abs] at hsq
    linarith [mul_nonneg hC.le (sq_nonneg (|s + y| - (d : ℝ) / (2 * C)))]
  have htri : |s| ≤ |s + y| + y := by
    simpa [abs_of_nonneg hy] using (abs_add_le (s + y) (-y))
  rw [hs]
  change (d : ℝ) * |s| - (d : ℝ)^2 / (4 * C) ≤ _
  linarith [mul_le_mul_of_nonneg_left htri hdR.le]

private theorem polarBodyRayWeight_openPos {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    (polarRayWeight (fun θ : polarUnitSphere d ↦
      convexBodySupport K (θ : Ambient d))).IsOpenPosMeasure := by
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let W := fun θ : polarUnitSphere d ↦ ENNReal.ofReal (((h θ)^d)⁻¹)
  let σ₀ := (volume : Measure (Ambient d)).toSphere
  let σ := unitSphereHaarProb d
  let ω := polarRayWeight h
  change ω.IsOpenPosMeasure
  have hσ : σ Set.univ = 1 := (probHaar_normalizations hd).2.2
  have hfinite : σ₀ Set.univ ≠ ∞ := by
    intro he
    change ((σ₀ Set.univ)⁻¹ • σ₀) Set.univ = 1 at hσ
    rw [he] at hσ
    simp at hσ
  let _ : σ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul σ₀ (ENNReal.inv_ne_zero.mpr hfinite)
  have hh : Continuous h := (convexBodySupport_continuous_pos K).1.comp continuous_subtypeVal
  have hpos : ∀ θ, 0 < h θ := (convexBodySupport_continuous_pos K).2
  have hm : Measurable W :=
    ((hh.pow d).inv₀ (fun θ ↦ pow_ne_zero _ (hpos θ).ne')).measurable.ennreal_ofReal
  have hW (θ : polarUnitSphere d) : W θ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (hpos θ) d))).ne'
  have hsupport : {θ | W θ ≠ 0} = Set.univ := Set.eq_univ_of_forall hW
  have hAC : σ ≪ ω := by
    intro S hS
    change σ.withDensity W S = 0 at hS
    have hz := (withDensity_apply_eq_zero hm).mp hS
    rwa [hsupport, Set.univ_inter] at hz
  exact hAC.isOpenPosMeasure

private theorem polarQuadratic_joint_continuous {d : ℕ} :
    Continuous (fun p : PolarMatrix d × Ambient d ↦ polarQuadratic p.1 p.2) := by
  unfold polarQuadratic
  exact continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd).mul
      (continuous_fst.matrix_elem i j)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd)))

private theorem polarQuadratic_smul_matrix {d : ℕ} (t : ℝ) (A : PolarMatrix d) (x : Ambient d) :
    polarQuadratic (t • A) x = t * polarQuadratic A x := by
  unfold polarQuadratic
  simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  ring

private theorem polarQuadratic_smul_vector {d : ℕ} (t : ℝ) (A : PolarMatrix d) (x : Ambient d) :
    polarQuadratic A (t • x) = t^2 * polarQuadratic A x := by
  unfold polarQuadratic
  simp_rw [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  ring

private theorem polarIntegrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    ContinuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ hf.continuousOn

private theorem polarIntegral_joint_continuous {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : X × Y → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ ∫ y, f (x,y) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hcomp : IsCompact (Metric.closedBall x 1 ×ˢ (Set.univ : Set Y)) :=
    (isCompact_closedBall x 1).prod isCompact_univ
  obtain ⟨B,hB⟩ := (hcomp.image hf.norm).bddAbove
  refine continuousAt_of_dominated (bound := fun _ ↦ B)
    (Filter.Eventually.of_forall (fun x' ↦
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    ?_ (integrable_const B)
    (Filter.Eventually.of_forall (fun y ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt))
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with x' hx'
  exact Filter.Eventually.of_forall (fun y ↦ hB ⟨(x',y), ⟨hx',Set.mem_univ y⟩,rfl⟩)

private noncomputable def polarBilinear {d : ℕ} (A : PolarMatrix d)
    (x y : Ambient d) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private theorem polarBilinear_add_left {d : ℕ} (A : PolarMatrix d) (x y z : Ambient d) :
    polarBilinear A (x + y) z = polarBilinear A x z + polarBilinear A y z := by
  unfold polarBilinear
  simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private theorem polarBilinear_add_right {d : ℕ} (A : PolarMatrix d) (x y z : Ambient d) :
    polarBilinear A x (y + z) = polarBilinear A x y + polarBilinear A x z := by
  unfold polarBilinear
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private theorem polarBilinear_single {d : ℕ} (A : PolarMatrix d) (i j : Fin d) :
    polarBilinear A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = A i j := by
  classical
  unfold polarBilinear
  simp [EuclideanSpace.single, PiLp.single_apply, Finset.sum_ite_eq']

private theorem polarQuadratic_zero_imp_matrix_zero {d : ℕ} {A : PolarMatrix d}
    (hA : A.IsSymm)
    (h : ∀ θ : polarUnitSphere d, polarQuadratic A (θ : Ambient d) = 0) : A = 0 := by
  have hall (x : Ambient d) : polarQuadratic A x = 0 := by
    by_cases hx : x = 0
    · subst x
      simp [polarQuadratic]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Ambient d := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    let θ : polarUnitSphere d := ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩
    have he : ‖x‖ • (θ : Ambient d) = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hz := polarQuadratic_smul_vector ‖x‖ A (θ : Ambient d)
    rw [he, h θ, mul_zero] at hz
    exact hz
  have hdiag (i : Fin d) : A i i = 0 := by
    have hi := hall (EuclideanSpace.single i 1)
    change polarBilinear A (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 at hi
    rwa [polarBilinear_single] at hi
  ext i j
  have hij := hall (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
  change polarBilinear A (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1 + EuclideanSpace.single j 1) = 0 at hij
  simp only [polarBilinear_add_left, polarBilinear_add_right, polarBilinear_single,
    hdiag, hA.apply i j] at hij
  change A i j = 0
  linarith

private noncomputable def polarQuadraticAbsIntegral {d : ℕ} (K : SymmetricBody d)
    (A : PolarMatrix d) : ℝ :=
  ∫ θ : polarUnitSphere d, |polarQuadratic A (θ : Ambient d)| ∂
    polarRayWeight (fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d))

private theorem polarQuadraticAbsIntegral_continuous {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    Continuous (polarQuadraticAbsIntegral K) := by
  let _ := polarBodyRayWeight_finite hd K
  let _ : CompactSpace (polarUnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  unfold polarQuadraticAbsIntegral
  have hf : Continuous (fun p : PolarMatrix d × polarUnitSphere d ↦
      |polarQuadratic p.1 (p.2 : Ambient d)|) :=
    (polarQuadratic_joint_continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).abs
  exact polarIntegral_joint_continuous hf

private theorem polarQuadraticAbsIntegral_pos {d : ℕ} (hd : 0 < d) (K : SymmetricBody d)
    {A : PolarMatrix d} (hA : A.IsSymm) (hA₀ : A ≠ 0) : 0 < polarQuadraticAbsIntegral K A := by
  let ω := polarRayWeight (fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d))
  let f := fun θ : polarUnitSphere d ↦ |polarQuadratic A (θ : Ambient d)|
  let _ : IsFiniteMeasure ω := polarBodyRayWeight_finite hd K
  let _ : ω.IsOpenPosMeasure := polarBodyRayWeight_openPos hd K
  let _ : CompactSpace (polarUnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hf : Continuous f :=
    (polarQuadratic_joint_continuous.comp (continuous_const.prodMk continuous_subtypeVal)).abs
  have hf₀ : 0 ≤ f := fun θ ↦ abs_nonneg _
  change 0 < ∫ θ, f θ ∂ω
  apply lt_of_le_of_ne (integral_nonneg hf₀)
  intro he
  have hae := (integral_eq_zero_iff_of_nonneg hf₀ (polarIntegrable_continuous hf)).mp he.symm
  have heq := (Continuous.ae_eq_iff_eq ω hf continuous_zero).mp hae
  apply hA₀ (polarQuadratic_zero_imp_matrix_zero hA (fun θ ↦ abs_eq_zero.mp (congrFun heq θ)))

private theorem polarQuadraticAbsIntegral_smul {d : ℕ} (K : SymmetricBody d)
    (t : ℝ) (ht : 0 ≤ t) (A : PolarMatrix d) :
    polarQuadraticAbsIntegral K (t • A) = t * polarQuadraticAbsIntegral K A := by
  unfold polarQuadraticAbsIntegral
  simp_rw [polarQuadratic_smul_matrix, abs_mul, abs_of_nonneg ht, integral_const_mul]

private theorem polarSymm_isClosed {d : ℕ} : IsClosed {A : PolarMatrix d | A.IsSymm} :=
  isClosed_eq continuous_id.matrix_transpose continuous_id

private theorem polarQuadraticAbsIntegral_coercive {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : PolarMatrix d, A.IsSymm →
      η * ‖A‖ ≤ polarQuadraticAbsIntegral K A := by
  let S := Metric.sphere (0 : PolarMatrix d) 1 ∩ {A : PolarMatrix d | A.IsSymm}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right polarSymm_isClosed
  have hn (A : PolarMatrix d) (hA : A ≠ 0) : ‖‖A‖⁻¹ • A‖ = 1 := by
    have hp : 0 < ‖A‖ := norm_pos_iff.mpr hA
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  let i : Fin d := ⟨0, hd⟩
  have hI : (1 : PolarMatrix d) ≠ 0 := by
    intro he
    have hi := congrFun (congrFun he i) i
    simp at hi
  have hSne : S.Nonempty :=
    ⟨‖(1 : PolarMatrix d)‖⁻¹ • (1 : PolarMatrix d),
      by simpa [Metric.mem_sphere, dist_zero_right] using hn 1 hI,
      Matrix.isSymm_one.smul _⟩
  obtain ⟨B,hB,hBmin⟩ := hS.exists_isMinOn hSne (polarQuadraticAbsIntegral_continuous hd K).continuousOn
  have hB₀ : B ≠ 0 := by
    intro he
    have hnB : ‖B‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hB.1
    simp [he] at hnB
  refine ⟨polarQuadraticAbsIntegral K B, polarQuadraticAbsIntegral_pos hd K hB.2 hB₀, ?_⟩
  intro A hA
  by_cases hA₀ : A = 0
  · subst A
    simp [polarQuadraticAbsIntegral, polarQuadratic]
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr hA₀
  have hmem : ‖A‖⁻¹ • A ∈ S :=
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hn A hA₀, hA.smul _⟩
  have hle : polarQuadraticAbsIntegral K B ≤ polarQuadraticAbsIntegral K (‖A‖⁻¹ • A) := hBmin hmem
  rw [polarQuadraticAbsIntegral_smul K _ (inv_pos.mpr hp).le, ← div_eq_inv_mul] at hle
  exact (le_div_iff₀ hp).mp hle

private theorem polarDefectObjective_continuous {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    Continuous (polarDefectObjective K) := by
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  let _ : IsFiniteMeasure ω := polarBodyRayWeight_finite hd K
  let _ : CompactSpace (polarUnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hh : Continuous h := (convexBodySupport_continuous_pos K).1.comp continuous_subtypeVal
  have hpos : ∀ θ, 0 < h θ := (convexBodySupport_continuous_pos K).2
  have hq : Continuous (fun p : PolarMatrix d × polarUnitSphere d ↦
      polarQuadratic p.1 (p.2 : Ambient d)) :=
    polarQuadratic_joint_continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hf : Continuous (fun p : PolarMatrix d × polarUnitSphere d ↦
      polarPenalty d (polarQuadratic p.1 (p.2 : Ambient d) / (h p.2)^2 - 1)) :=
    (polarPenalty_continuous_atDim hd).comp
      ((hq.div ((hh.comp continuous_snd).pow 2) (fun p ↦ pow_ne_zero _ (hpos p.2).ne')).sub continuous_const)
  change Continuous (fun A : PolarMatrix d ↦
    (∫ θ : polarUnitSphere d, polarPenalty d (polarQuadratic A (θ : Ambient d) / (h θ)^2 - 1) ∂ω) /
      ω.real Set.univ)
  exact (polarIntegral_joint_continuous hf).div_const _

private theorem polarDefectObjective_coercive {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    ∃ r B : ℝ, 0 < r ∧ ∀ A : PolarMatrix d, A.IsSymm →
      r * ‖A‖ - B ≤ polarDefectObjective K A := by
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  let m := ω.real Set.univ
  let c := (d : ℝ)^2 / (4 * polarPenaltyCoefficient d)
  let B := (d : ℝ) + c
  let _ : IsFiniteMeasure ω := polarBodyRayWeight_finite hd K
  let _ : CompactSpace (polarUnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hh : Continuous h := (convexBodySupport_continuous_pos K).1.comp continuous_subtypeVal
  have hpos : ∀ θ, 0 < h θ := (convexBodySupport_continuous_pos K).2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < m := polarBodyRayWeight_mass_pos hd K
  obtain ⟨H₀,hH₀⟩ := (isCompact_range hh).bddAbove
  let H := max 1 H₀
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hupper (θ : polarUnitSphere d) : h θ ≤ H :=
    (hH₀ ⟨θ,rfl⟩).trans (le_max_right _ _)
  obtain ⟨η,hη,hN⟩ := polarQuadraticAbsIntegral_coercive hd K
  let e := (d : ℝ) / H^2
  have he : 0 < e := div_pos hdR (pow_pos hH _)
  refine ⟨e * η / m,B, div_pos (mul_pos he hη) hm, ?_⟩
  intro A hA
  let q := fun θ : polarUnitSphere d ↦ polarQuadratic A (θ : Ambient d)
  let p := fun θ : polarUnitSphere d ↦ polarPenalty d (q θ / (h θ)^2 - 1)
  have hq : Continuous q := polarQuadratic_joint_continuous.comp (continuous_const.prodMk continuous_subtypeVal)
  have hp : Continuous p := (polarPenalty_continuous_atDim hd).comp
    ((hq.div (hh.pow _) (fun θ ↦ pow_ne_zero _ (hpos θ).ne')).sub continuous_const)
  have hpI : Integrable p ω := polarIntegrable_continuous hp
  have hqI : Integrable (fun θ ↦ e * |q θ|) ω :=
    (polarIntegrable_continuous hq.abs).const_mul e
  have hconst : Integrable (fun _ : polarUnitSphere d ↦ B) ω := integrable_const B
  have hpoint (θ : polarUnitSphere d) : e * |q θ| - B ≤ p θ := by
    have hle : |q θ| / H^2 ≤ |q θ / (h θ)^2| := by
      rw [abs_div, abs_of_pos (pow_pos (hpos θ) _)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (hpos θ) _)
        (pow_le_pow_left₀ (hpos θ).le (hupper θ) _)
    have ht : |q θ| / H^2 - 1 ≤ |q θ / (h θ)^2 - 1| := calc
      _ ≤ |q θ / (h θ)^2| - 1 := sub_le_sub_right hle _
      _ ≤ _ := by
        simpa only [abs_one] using (abs_sub_abs_le_abs_sub (q θ / (h θ)^2) (1 : ℝ))
    have hΦ := polarPenalty_linear_bound hd (q θ / (h θ)^2 - 1)
    change (d : ℝ) * |q θ / (h θ)^2 - 1| - c ≤ p θ at hΦ
    have hlin := mul_le_mul_of_nonneg_left ht hdR.le
    unfold e B
    rw [div_mul_eq_mul_div]
    rw [mul_sub, mul_one, ← mul_div_assoc] at hlin
    linarith
  have htotal : (∫ θ, e * |q θ| - B ∂ω) ≤ ∫ θ, p θ ∂ω :=
    integral_mono (hqI.sub hconst) hpI hpoint
  rw [integral_sub hqI hconst, integral_const_mul, integral_const, smul_eq_mul] at htotal
  change e * polarQuadraticAbsIntegral K A - m * B ≤ ∫ θ, p θ ∂ω at htotal
  change ((e * η / m) * ‖A‖ - B) ≤ (∫ θ, p θ ∂ω) / m
  have hrewrite : (e * η / m) * ‖A‖ - B = (e * (η * ‖A‖) - m * B) / m := by
    field_simp [hm.ne']
  rw [hrewrite]
  apply div_le_div_of_nonneg_right _ hm.le
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (hN A hA) he.le) _).trans htotal

/-- The infimum is realized by a symmetric matrix that minimizes the exact objective. -/
theorem polarDelta_attained_nonneg {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    0 ≤ polarDelta K ∧
      ∃ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm ∧
        polarDefectObjective K A = polarDelta K ∧
        ∀ A' : Matrix (Fin d) (Fin d) ℝ, A'.IsSymm →
          polarDefectObjective K A ≤ polarDefectObjective K A' := by
  obtain ⟨r,B,hr,hbound⟩ := polarDefectObjective_coercive hd K
  let z := polarDefectObjective K 0
  let R := max 0 ((z + B + 1) / r)
  let S := Metric.closedBall (0 : PolarMatrix d) R ∩ {A : PolarMatrix d | A.IsSymm}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right polarSymm_isClosed
  have h0 : (0 : PolarMatrix d) ∈ S :=
    ⟨by rw [Metric.mem_closedBall, dist_self]; exact le_max_left _ _,
      Matrix.isSymm_zero⟩
  have hR : z + B < r * R := by
    have hh := (div_le_iff₀ hr).mp (le_max_right 0 ((z + B + 1) / r))
    rw [mul_comm R r] at hh
    linarith
  obtain ⟨A,hA,hmin⟩ := hS.exists_isMinOn ⟨0,h0⟩
    (polarDefectObjective_continuous hd K).continuousOn
  have hminAll (A' : PolarMatrix d) (hA' : A'.IsSymm) :
      polarDefectObjective K A ≤ polarDefectObjective K A' := by
    by_cases hR' : ‖A'‖ ≤ R
    · exact hmin ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hR',hA'⟩
    · have hl := hbound A' hA'
      have hmul := mul_lt_mul_of_pos_left (lt_of_not_ge hR') hr
      have hz := hmin h0
      change polarDefectObjective K A ≤ z at hz
      linarith
  have hleast : IsLeast (polarDefectObjective K '' {A' : PolarMatrix d | A'.IsSymm})
      (polarDefectObjective K A) := by
    refine ⟨⟨A,hA.2,rfl⟩,?_⟩
    rintro _ ⟨A',hA',rfl⟩
    exact hminAll A' hA'
  exact ⟨polarDelta_nonneg hd K,A,hA.2,hleast.csInf_eq.symm,hminAll⟩

end

open scoped MatrixOrder

private theorem polarDefectObjective_zero_iff_sphere {d : ℕ} (hd : 0 < d) (K : SymmetricBody d)
    (A : PolarMatrix d) :
    polarDefectObjective K A = 0 ↔ ∀ θ : polarUnitSphere d,
      polarQuadratic A (θ : Ambient d) = (convexBodySupport K (θ : Ambient d))^2 := by
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  let q := fun θ : polarUnitSphere d ↦ polarQuadratic A (θ : Ambient d)
  let p := fun θ : polarUnitSphere d ↦ polarPenalty d (q θ / (h θ)^2 - 1)
  let _ : IsFiniteMeasure ω := polarBodyRayWeight_finite hd K
  let _ : ω.IsOpenPosMeasure := polarBodyRayWeight_openPos hd K
  let _ : CompactSpace (polarUnitSphere d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hh : Continuous h := (convexBodySupport_continuous_pos K).1.comp continuous_subtypeVal
  have hpos : ∀ θ, 0 < h θ := (convexBodySupport_continuous_pos K).2
  have hm : 0 < ω.real Set.univ := polarBodyRayWeight_mass_pos hd K
  have hq : Continuous q := polarQuadratic_joint_continuous.comp (continuous_const.prodMk continuous_subtypeVal)
  have hp : Continuous p := (polarPenalty_continuous_atDim hd).comp
    ((hq.div (hh.pow _) (fun θ ↦ pow_ne_zero _ (hpos θ).ne')).sub continuous_const)
  change (∫ θ, p θ ∂ω) / ω.real Set.univ = 0 ↔ ∀ θ, q θ = (h θ)^2
  constructor
  · intro hzero
    have hz : ∫ θ, p θ ∂ω = 0 := by
      have hz' := (div_eq_iff hm.ne').mp hzero
      rwa [zero_mul] at hz'
    have ha := (integral_eq_zero_iff_of_nonneg
      (fun θ ↦ polarPenalty_nonneg_at hd (q θ / (h θ)^2 - 1))
      (polarIntegrable_continuous hp)).mp hz
    have he := (Continuous.ae_eq_iff_eq ω hp continuous_zero).mp ha
    intro θ
    have hθ := (polarPenalty_eq_zero_atDim hd (q θ / (h θ)^2 - 1)).mp (congrFun he θ)
    have hu := (div_eq_iff (pow_ne_zero 2 (hpos θ).ne')).mp (sub_eq_zero.mp hθ)
    simpa using hu
  · intro hzero
    have he : p = 0 := by
      funext θ
      change polarPenalty d (q θ / (h θ)^2 - 1) = 0
      rw [hzero θ, div_self (pow_ne_zero 2 (hpos θ).ne'), sub_self]
      exact (polarPenalty_eq_zero_atDim hd 0).mpr rfl
    simp only [he, Pi.zero_apply, integral_zero, zero_div]

private theorem polarSupport_isGreatest {d : ℕ} (K : SymmetricBody d) (y : Ambient d) :
    IsGreatest ((fun x : Ambient d ↦ inner ℝ x y) '' (K.val : Set (Ambient d)))
      (convexBodySupport K y) := by
  have hc : IsCompact ((fun x : Ambient d ↦ inner ℝ x y) '' (K.val : Set (Ambient d))) :=
    K.val.isCompact.image (continuous_id.inner continuous_const)
  exact ⟨hc.sSup_mem (K.val.nonempty.image _), fun z hz ↦ le_csSup hc.bddAbove hz⟩

private theorem polarSupport_nonneg_smul {d : ℕ} (K : SymmetricBody d)
    (r : ℝ) (hr : 0 ≤ r) (y : Ambient d) :
    convexBodySupport K (r • y) = r * convexBodySupport K y := by
  apply le_antisymm
  · obtain ⟨z,hz,hz'⟩ := (polarSupport_isGreatest K (r • y)).1
    change inner ℝ z (r • y) = convexBodySupport K (r • y) at hz'
    rw [← hz', real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left ((polarSupport_isGreatest K y).2 ⟨z,hz,rfl⟩) hr
  · obtain ⟨z,hz,hz'⟩ := (polarSupport_isGreatest K y).1
    change inner ℝ z y = convexBodySupport K y at hz'
    rw [← hz', ← real_inner_smul_right]
    exact (polarSupport_isGreatest K (r • y)).2 ⟨z,hz,rfl⟩

private theorem polarQuadratic_support_sq {d : ℕ} (K : SymmetricBody d) (A : PolarMatrix d)
    (h : ∀ θ : polarUnitSphere d,
      polarQuadratic A (θ : Ambient d) = (convexBodySupport K (θ : Ambient d))^2) :
    ∀ x : Ambient d, polarQuadratic A x = (convexBodySupport K x)^2 := by
  intro x
  by_cases hx : x = 0
  · subst x
    have hzero : convexBodySupport K (0 : Ambient d) = 0 := by
      obtain ⟨z,hz,he⟩ := (polarSupport_isGreatest K (0 : Ambient d)).1
      simpa using he.symm
    simp [polarQuadratic,hzero]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Ambient d := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  let θ : polarUnitSphere d := ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩
  have he : ‖x‖ • (θ : Ambient d) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← he, polarQuadratic_smul_vector, h θ, polarSupport_nonneg_smul _ _ hn.le, mul_pow]

private theorem polarSupport_pos_of_ne_zero {d : ℕ} (K : SymmetricBody d) {x : Ambient d}
    (hx : x ≠ 0) : 0 < convexBodySupport K x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Ambient d := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  let θ : polarUnitSphere d := ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu⟩
  have he : ‖x‖ • (θ : Ambient d) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← he, polarSupport_nonneg_smul _ _ hn.le]
  exact mul_pos hn ((convexBodySupport_continuous_pos K).2 θ)

private theorem polarQuadratic_eq_inner {d : ℕ} (A : PolarMatrix d) (x : Ambient d) :
    polarQuadratic A x = inner ℝ x (A.toEuclideanLin x) := by
  simp only [polarQuadratic, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
    star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  ring

private theorem polarQuadratic_posDef {d : ℕ} (K : SymmetricBody d) {A : PolarMatrix d}
    (hA : A.IsSymm) (h : ∀ x, polarQuadratic A x = (convexBodySupport K x)^2) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hA, ?_⟩
  intro x hx
  let u : Ambient d := WithLp.toLp 2 x
  have hu : u ≠ 0 := by simpa [u] using hx
  have hp : 0 < polarQuadratic A u := by
    rw [h]
    exact pow_pos (polarSupport_pos_of_ne_zero K hu) _
  rw [star_trivial, dotProduct_comm]
  simpa [polarQuadratic_eq_inner, EuclideanSpace.inner_eq_star_dotProduct, u] using hp

private theorem polarEllipsoid_support {d : ℕ} (L : Ambient d ≃ₗ[ℝ] Ambient d) (y : Ambient d) :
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

private theorem polarSupport_subset {d : ℕ} {S T : Set (Ambient d)}
    (hT : Convex ℝ T) (hTc : IsClosed T)
    (hsup : ∀ y : Ambient d, ∃ a : ℝ,
      IsGreatest ((fun x : Ambient d ↦ inner ℝ x y) '' S) a ∧
      IsGreatest ((fun x : Ambient d ↦ inner ℝ x y) '' T) a) : S ⊆ T := by
  intro x hx
  by_contra hxt
  obtain ⟨f,r,hr,hrx⟩ := geometric_hahn_banach_closed_point hT hTc hxt
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ (Ambient d)).surjective f
  have he (z : Ambient d) : f z = inner ℝ z y := by
    rw [← hy, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  obtain ⟨a,ha,hTa⟩ := hsup y
  obtain ⟨t,ht,hta⟩ := hTa.1
  change inner ℝ t y = a at hta
  have hxtop := ha.2 ⟨x,hx,rfl⟩
  change inner ℝ x y ≤ a at hxtop
  have ht' := hr t ht
  rw [he, hta] at ht'
  rw [he] at hrx
  linarith

private theorem polarEllipsoid_eq_of_support {d : ℕ} (K : SymmetricBody d)
    (L : Ambient d ≃ₗ[ℝ] Ambient d)
    (h : ∀ y, convexBodySupport K y = ‖L.toLinearMap.adjoint y‖) :
    (K.val : Set (Ambient d)) = (fun x ↦ L x) '' polarUnitBall d := by
  have hc : Convex ℝ ((fun x ↦ L x) '' polarUnitBall d) :=
    (convex_closedBall (0 : Ambient d) 1).linear_image L.toLinearMap
  have hclosed : IsClosed ((fun x ↦ L x) '' polarUnitBall d) :=
    ((isCompact_closedBall (0 : Ambient d) 1).image
      L.toLinearMap.continuous_of_finiteDimensional).isClosed
  apply Set.Subset.antisymm
  · apply polarSupport_subset hc hclosed
    intro y
    exact ⟨_, (h y) ▸ polarSupport_isGreatest K y, polarEllipsoid_support L y⟩
  · apply polarSupport_subset K.val.convex K.val.isCompact.isClosed
    intro y
    exact ⟨_, (h y).symm ▸ polarEllipsoid_support L y, polarSupport_isGreatest K y⟩

private theorem polarQuadratic_factor {d : ℕ} (M : PolarMatrix d) (y : Ambient d) :
    polarQuadratic (M * M.conjTranspose) y = ‖M.toEuclideanLin.adjoint y‖^2 := by
  rw [polarQuadratic_eq_inner]
  change inner ℝ y (Matrix.toLpLin 2 2 (M * M.conjTranspose) y) = _
  rw [Matrix.toLpLin_mul_same]
  change inner ℝ y (M.toEuclideanLin (M.conjTranspose.toEuclideanLin y)) = _
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

private theorem polarEllipsoid_of_quadratic {d : ℕ} (K : SymmetricBody d)
    {A : PolarMatrix d} (hA : A.IsSymm)
    (h : ∀ y : Ambient d, polarQuadratic A y = (convexBodySupport K y)^2) :
    IsCenteredEllipsoid K := by
  have hPD := polarQuadratic_posDef K hA h
  let _ := Matrix.instNonnegSpectrumClass (n := Fin d) (𝕜 := ℝ)
  obtain ⟨S,hS,_,hSsq⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hPD.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hPD.posSemidef.nonneg)
  have hSdet : IsUnit S.det := by
    apply (Matrix.isUnit_iff_isUnit_det S).mp
    apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
    rw [pow_two, hSsq]
    exact hPD.isUnit
  have hSS : S * S.conjTranspose = A := by
    change S.conjTranspose = S at hS
    rwa [hS]
  let L := Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis S hSdet
  have hL : L.toLinearMap = S.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  refine ⟨L, polarEllipsoid_eq_of_support K L (fun y ↦ ?_)⟩
  have hf := polarQuadratic_factor S y
  rw [hSS, h, ← hL] at hf
  have hh : 0 ≤ convexBodySupport K y := by
    by_cases hy : y = 0
    · subst y
      obtain ⟨z,hz,he⟩ := (polarSupport_isGreatest K (0 : Ambient d)).1
      simpa using he.le
    · exact (polarSupport_pos_of_ne_zero K hy).le
  exact (pow_left_inj₀ hh (norm_nonneg (L.toLinearMap.adjoint y)) (by decide : 2 ≠ 0)).mp hf

private theorem polarQuadratic_of_ellipsoid {d : ℕ} (K : SymmetricBody d)
    (h : IsCenteredEllipsoid K) :
    ∃ A : PolarMatrix d, A.IsSymm ∧ ∀ y : Ambient d,
      polarQuadratic A y = (convexBodySupport K y)^2 := by
  obtain ⟨L,hL⟩ := h
  let M : PolarMatrix d := Matrix.toEuclideanLin.symm L.toLinearMap
  have hM : M.toEuclideanLin = L.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hs : (M * M.conjTranspose).IsSymm := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_mul_transpose_self M
  refine ⟨M * M.conjTranspose, hs, fun y ↦ ?_⟩
  have hK := polarSupport_isGreatest K y
  rw [hL] at hK
  have he := hK.unique (polarEllipsoid_support L y)
  rw [polarQuadratic_factor, hM, he]

/-- The exact variational correction vanishes precisely for centered ellipsoids. -/
theorem polarDelta_eq_zero_iff_centeredEllipsoid {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) :
    polarDelta K = 0 ↔ IsCenteredEllipsoid K := by
  constructor
  · intro hz
    obtain ⟨_,A,hA,hAeq,_⟩ := polarDelta_attained_nonneg hd K
    have ha : polarDefectObjective K A = 0 := hAeq.trans hz
    exact polarEllipsoid_of_quadratic K hA
      (polarQuadratic_support_sq K A ((polarDefectObjective_zero_iff_sphere hd K A).mp ha))
  · intro hK
    obtain ⟨A,hA,hq⟩ := polarQuadratic_of_ellipsoid K hK
    have ha := (polarDefectObjective_zero_iff_sphere hd K A).mpr (fun θ ↦ hq θ)
    exact le_antisymm ((polarDelta_le_objective hd K hA).trans_eq ha) (polarDelta_nonneg hd K)

end TuranConvex
