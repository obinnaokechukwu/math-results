module

public import TuranConvex.Interface
import all TuranConvex.Interface

public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace TuranConvex

/-- Expose the same canonical scalar-multiplication operation to standard
measure rewrites after fixing its proof witness in the shared interface. -/
private theorem ballHaar_measure_formula (d : ℕ) : unitBallHaarProb d =
    (let μ : Measure (Ambient d) := volume
     (μ (polarUnitBall d))⁻¹ • μ.restrict (polarUnitBall d)) := rfl

private theorem sphereHaar_measure_formula (d : ℕ) : unitSphereHaarProb d =
    (let σ := (volume : Measure (Ambient d)).toSphere
     (σ Set.univ)⁻¹ • σ) := rfl

private theorem unitBallHaar_mass_bounds (d : ℕ) :
    (volume : Measure (Ambient d)) (polarUnitBall d) ≠ 0 ∧
    (volume : Measure (Ambient d)) (polarUnitBall d) ≠ ∞ := by
  refine ⟨(Metric.measure_closedBall_pos volume (0 : Ambient d) zero_lt_one).ne', ?_⟩
  exact measure_closedBall_lt_top.ne

private theorem dim_nontrivial {d : ℕ} (hd : 0 < d) : Nontrivial (Ambient d) :=
  Module.finrank_pos_iff.mp (by simpa [Ambient] using hd : 0 < Module.finrank ℝ (Ambient d))

private theorem toSphere_eq_dim_mul_ball {d : ℕ} (hd : 0 < d) :
    ((volume : Measure (Ambient d)).toSphere) Set.univ =
      (d : ℝ≥0∞) * (volume : Measure (Ambient d)) (polarUnitBall d) := by
  let _ : Nontrivial (Ambient d) := dim_nontrivial hd
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, polarUnitBall,
    Measure.addHaar_closedBall_eq_addHaar_ball]

theorem probHaar_normalizations {d : ℕ} (hd : 0 < d) :
    0 < polarUnitBallVolume d ∧
    unitBallHaarProb d Set.univ = 1 ∧ unitSphereHaarProb d Set.univ = 1 := by
  obtain ⟨hb₀, hbtop⟩ := unitBallHaar_mass_bounds d
  have hs₀ : ((volume : Measure (Ambient d)).toSphere) Set.univ ≠ 0 := by
    rw [toSphere_eq_dim_mul_ball hd]
    exact mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hd)) hb₀
  have hstop : ((volume : Measure (Ambient d)).toSphere) Set.univ ≠ ∞ := by
    rw [toSphere_eq_dim_mul_ball hd]
    exact ENNReal.mul_ne_top (by simp) hbtop
  refine ⟨ENNReal.toReal_pos hb₀ hbtop, ?_, ?_⟩
  · rw [ballHaar_measure_formula, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      mul_comm, ENNReal.mul_inv_cancel hb₀ hbtop]
  · rw [sphereHaar_measure_formula, smul_apply, smul_eq_mul, mul_comm,
      ENNReal.mul_inv_cancel hs₀ hstop]

theorem integral_norm_pow_unitBallProb {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (∫ x : Ambient d, ‖x‖ ^ k ∂unitBallHaarProb d) =
      (d : ℝ) / ((d : ℝ) + (k : ℝ)) := by
  let _ : Nontrivial (Ambient d) := dim_nontrivial hd
  let F : ℝ → ℝ := (Set.Iic 1).indicator (fun r : ℝ ↦ r ^ k)
  have hL : (fun x : Ambient d ↦ F ‖x‖) =
      (polarUnitBall d).indicator (fun x : Ambient d ↦ ‖x‖ ^ k) := by
    funext x
    have hi : x ∈ polarUnitBall d ↔ ‖x‖ ≤ 1 := by simp [polarUnitBall, Metric.mem_closedBall]
    by_cases hx : ‖x‖ ≤ 1 <;> simp [F, hx, hi]
  have hR : (fun r : ℝ ↦ r ^ (d - 1) • F r) =
      (Set.Iic 1).indicator (fun r : ℝ ↦ r ^ (d - 1 + k)) := by
    funext r
    by_cases hr : r ≤ 1 <;> simp [F, Set.indicator, hr, smul_eq_mul, pow_add]
  have hB : MeasurableSet (polarUnitBall d) := Metric.isClosed_closedBall.measurableSet
  have hrad := integral_fun_norm_addHaar (volume : Measure (Ambient d)) F
  rw [hL, integral_indicator hB, finrank_euclideanSpace_fin, hR,
    setIntegral_indicator measurableSet_Iic] at hrad
  change (∫ x in polarUnitBall d, ‖x‖ ^ k) =
    d • (volume : Measure (Ambient d)).real (Metric.ball 0 1) •
      ∫ r in Set.Ioc (0 : ℝ) 1, r ^ (d - 1 + k) at hrad
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow] at hrad
  have hpow : d - 1 + k + 1 = d + k := by omega
  have hzero : (0 : ℝ) ^ (d - 1 + k + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
  rw [one_pow, hzero, sub_zero] at hrad
  have hcast : (↑(d - 1 + k) : ℝ) + 1 = (d : ℝ) + (k : ℝ) := by
    exact_mod_cast hpow
  rw [hcast, nsmul_eq_mul, smul_eq_mul,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball _ (0 : Ambient d) 1] at hrad
  rw [ballHaar_measure_formula, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hrad]
  have hb : (volume : Measure (Ambient d)).real (Metric.closedBall 0 1) ≠ 0 :=
    (probHaar_normalizations hd).1.ne'
  change ((volume : Measure (Ambient d)).real (Metric.closedBall 0 1))⁻¹ * _ = _
  field_simp [hb]

private noncomputable def coordSwap {d : ℕ} (i j : Fin d) : Ambient d ≃ₗᵢ[ℝ] Ambient d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private theorem coordSwap_apply {d : ℕ} (i j : Fin d) (x : Ambient d) :
    coordSwap i j x i = x j := by
  classical
  change x ((Equiv.swap i j).symm i) = x j
  simp

private theorem coordSwap_preserves_unitBall {d : ℕ} (i j : Fin d) :
    MeasurePreserving (coordSwap i j) (unitBallHaarProb d) (unitBallHaarProb d) := by
  let Q := coordSwap i j
  have hpre : Q ⁻¹' polarUnitBall d = polarUnitBall d := by
    ext x
    simp [Q, polarUnitBall, Metric.mem_closedBall]
  have hp := Q.measurePreserving.restrict_preimage_emb Q.toHomeomorph.measurableEmbedding
    (polarUnitBall d)
  rw [hpre] at hp
  exact ⟨hp.measurable, by rw [ballHaar_measure_formula, Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]⟩

private theorem integrableOn_unitBall_of_continuous {d : ℕ} {f : Ambient d → ℝ}
    (hf : Continuous f) : Integrable f (unitBallHaarProb d) := by
  have h : IntegrableOn f (polarUnitBall d) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  exact h.smul_measure (ENNReal.inv_ne_top.mpr (unitBallHaar_mass_bounds d).1)

theorem integral_coordinate_sq_unitBallProb {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (∫ x : Ambient d, (x i) ^ 2 ∂unitBallHaarProb d) =
      1 / ((d : ℝ) + 2) := by
  let B := unitBallHaarProb d
  let E (j : Fin d) (x : Ambient d) : ℝ := (x j)^2
  have hin (j : Fin d) : Integrable (E j) B :=
    integrableOn_unitBall_of_continuous ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).pow 2)
  have heq (j : Fin d) : (∫ x, E j x ∂B) = (∫ x, E i x ∂B) := by
    simpa only [E, coordSwap_apply] using
      (coordSwap_preserves_unitBall i j).integral_comp (coordSwap i j).toHomeomorph.measurableEmbedding (E i)
  have hS : (d : ℝ) * (∫ x, E i x ∂B) = (d : ℝ) / ((d : ℝ) + 2) :=
    calc
      _ = ∑ _j : Fin d, ∫ x, E i x ∂B := by simp [nsmul_eq_mul]
      _ = ∑ j : Fin d, ∫ x, E j x ∂B := Finset.sum_congr rfl fun j _ ↦ (heq j).symm
      _ = ∫ x, ∑ j : Fin d, E j x ∂B := (integral_finsetSum _ (fun j _ ↦ hin j)).symm
      _ = ∫ x : Ambient d, ‖x‖ ^ 2 ∂B := by simp only [E, ← EuclideanSpace.real_norm_sq_eq]
      _ = _ := integral_norm_pow_unitBallProb hd 2
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  change (∫ x, E i x ∂B) = _
  apply mul_left_cancel₀ hD
  rw [hS]
  ring

private noncomputable def coordSwapSphere {d : ℕ} (i j : Fin d) :
    polarUnitSphere d ≃ₜ polarUnitSphere d :=
  (coordSwap i j).toHomeomorph.subtype fun x ↦ by
    simp

private theorem coordSwap_preserves_unitSphere {d : ℕ} (i j : Fin d) :
    MeasurePreserving (coordSwapSphere i j) (unitSphereHaarProb d) (unitSphereHaarProb d) := by
  let μ : Measure (Ambient d) := volume
  let Q := coordSwap i j
  let q := coordSwapSphere i j
  have hq (θ : polarUnitSphere d) : (q θ : Ambient d) = Q θ := rfl
  have hqinv (θ : polarUnitSphere d) : (q.symm θ : Ambient d) = Q.symm θ := by
    apply Q.injective
    rw [← hq, q.apply_symm_apply, Q.apply_symm_apply]
  have hcone (A : Set (polarUnitSphere d)) :
      Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)) =
        Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (q ⁻¹' A)) := by
    ext x
    simp only [Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hx⟩
      refine ⟨r, hr, (q.symm θ : Ambient d), ⟨q.symm θ, ?_, rfl⟩, ?_⟩
      · change q (q.symm θ) ∈ A
        simpa using hθ
      · change r • (θ : Ambient d) = Q x at hx
        change r • (q.symm θ : Ambient d) = x
        rw [hqinv, ← Q.symm.map_smul, hx, Q.symm_apply_apply]
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hx⟩
      refine ⟨r, hr, (q θ : Ambient d), ⟨q θ, hθ, rfl⟩, ?_⟩
      change r • (θ : Ambient d) = x at hx
      change r • (q θ : Ambient d) = Q x
      rw [hq, ← Q.map_smul, hx]
  have hp : MeasurePreserving q μ.toSphere μ.toSphere := by
    refine ⟨q.continuous.measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply q.continuous.measurable hA,
      μ.toSphere_apply' (q.continuous.measurable hA), μ.toSphere_apply' hA,
      ← hcone A, Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding]
  exact ⟨hp.measurable, by rw [sphereHaar_measure_formula, Measure.map_smul _ hp.measurable.aemeasurable, hp.map_eq]⟩

theorem integral_coordinate_sq_unitSphereProb {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (∫ θ : polarUnitSphere d, ((θ : Ambient d) i) ^ 2 ∂unitSphereHaarProb d) =
      1 / (d : ℝ) := by
  let S := unitSphereHaarProb d
  let _ : IsProbabilityMeasure S := ⟨(probHaar_normalizations hd).2.2⟩
  let E (j : Fin d) (θ : polarUnitSphere d) : ℝ := ((θ : Ambient d) j)^2
  have hn (θ : polarUnitSphere d) : ‖(θ : Ambient d)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp θ.property
  have hin (j : Fin d) : Integrable (E j) S := by
    have hc : Continuous (E j) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtypeVal).pow 2
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro θ
    have hj : |(θ : Ambient d) j| ≤ 1 := by
      simpa [Real.norm_eq_abs, hn θ] using PiLp.norm_apply_le (θ : Ambient d) j
    rw [Real.norm_of_nonneg (sq_nonneg ((θ : Ambient d) j))]
    simpa only [E, sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hj
  have heq (j : Fin d) : (∫ θ, E j θ ∂S) = ∫ θ, E i θ ∂S := by
    have hE (θ : polarUnitSphere d) : E i (coordSwapSphere i j θ) = E j θ := by
      change (coordSwap i j (θ : Ambient d) i)^2 = _
      rw [coordSwap_apply]
    simpa only [hE] using (coordSwap_preserves_unitSphere i j).integral_comp
      (coordSwapSphere i j).measurableEmbedding (E i)
  have hsum : (fun θ : polarUnitSphere d ↦ ∑ j : Fin d, E j θ) = fun _ ↦ 1 := by
    funext θ
    simp [E, ← EuclideanSpace.real_norm_sq_eq, hn θ]
  have hS : (d : ℝ) * (∫ θ, E i θ ∂S) = 1 := calc
    _ = ∑ _j : Fin d, ∫ θ, E i θ ∂S := by simp [nsmul_eq_mul]
    _ = ∑ j : Fin d, ∫ θ, E j θ ∂S := Finset.sum_congr rfl fun j _ ↦ (heq j).symm
    _ = ∫ θ, ∑ j : Fin d, E j θ ∂S := (integral_finsetSum _ (fun j _ ↦ hin j)).symm
    _ = _ := by rw [hsum]; simp
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  change (∫ θ, E i θ ∂S) = _
  apply mul_left_cancel₀ hD
  rw [hS, mul_one_div, div_self hD]

theorem integral_centered_norm_sq_unitBallProb {d : ℕ} (hd : 0 < d) :
    (∫ x : Ambient d, (‖x‖ ^ 2 - (d : ℝ) / ((d : ℝ) + 2)) ^ 2
      ∂unitBallHaarProb d) =
      4 * (d : ℝ) / (((d : ℝ) + 4) * ((d : ℝ) + 2) ^ 2) := by
  let B := unitBallHaarProb d
  let n : ℝ := (d : ℝ)
  let m : ℝ := n / (n + 2)
  let _ : IsProbabilityMeasure B := ⟨(probHaar_normalizations hd).2.1⟩
  have hm₂ : (∫ x : Ambient d, ‖x‖^2 ∂B) = m := integral_norm_pow_unitBallProb hd 2
  have hm₄ : (∫ x : Ambient d, ‖x‖^4 ∂B) = n / (n + 4) := integral_norm_pow_unitBallProb hd 4
  have hi₂ : Integrable (fun x : Ambient d ↦ ‖x‖^2) B :=
    integrableOn_unitBall_of_continuous (continuous_norm.pow _)
  have hi₄ : Integrable (fun x : Ambient d ↦ ‖x‖^4) B :=
    integrableOn_unitBall_of_continuous (continuous_norm.pow _)
  change (∫ x : Ambient d, (‖x‖ ^ 2 - m)^2 ∂B) = 4 * n / ((n + 4) * (n + 2)^2)
  calc
    _ = ∫ x : Ambient d, (‖x‖^4 - (2*m)*‖x‖^2) + m^2 ∂B := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = n / (n + 4) - (2*m)*m + m^2 := by
      have ha := integral_add (f := fun x : Ambient d ↦ ‖x‖ ^ 4 - (2*m)*‖x‖^2)
        (g := fun _ : Ambient d ↦ m^2) (hi₄.sub (hi₂.const_mul (2*m))) (integrable_const _)
      have hs := integral_sub (f := fun x : Ambient d ↦ ‖x‖ ^ 4)
        (g := fun x : Ambient d ↦ (2*m)*‖x‖^2) hi₄ (hi₂.const_mul (2*m))
      rw [ha, hs, integral_const_mul, hm₂, hm₄]
      simp
    _ = _ := by
      have hn : 0 ≤ n := by positivity
      dsimp [m]
      field_simp
      ring

end TuranConvex
