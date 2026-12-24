module

public import TuranConvex.GaussianPositivity
import all TuranConvex.Interface
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open Filter MeasureTheory
open scoped ComplexOrder FourierTransform Topology

namespace TuranConvex

private theorem iid_pair_eval_measurePreserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (i j : Fin (n+1)) (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin (n+1) → X ↦ (x i, x j))
      (Measure.pi (fun _ : Fin (n+1) ↦ μ)) (μ.prod μ) := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) i
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (n+1) ↦ μ))
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) := measurePreserving_piFinSuccAbove _ i
  have hp : MeasurePreserving (fun p : X × (Fin n → X) ↦ (p.1, p.2 k))
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin n ↦ μ) k)
  convert hp.comp he using 1
  funext x
  change (x i, x j) = (x i, x (i.succAbove k))
  rw [hk]

private theorem integral_complex_nonnegative {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {F : X → ℂ} (hi : Integrable F ν) (hn : ∀ x, (0:ℂ) ≤ F x) :
    (0 : ℂ) ≤ ∫ x, F x ∂ν := by
  have hr : (∫ x, (F x).re ∂ν) = (∫ x, F x ∂ν).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hi
  have hm : (∫ x, (F x).im ∂ν) = (∫ x, F x ∂ν).im := by
    simpa only [RCLike.im_eq_complex_im] using integral_im hi
  refine Complex.nonneg_iff.mpr ⟨?_,?_⟩
  · rw [← hr]
    exact integral_nonneg (fun x ↦ (Complex.nonneg_iff.mp (hn x)).1)
  · rw [← hm]
    have him (x) : (F x).im = 0 := (Complex.nonneg_iff.mp (hn x)).2.symm
    simp [him]

theorem positiveDefinite_modulated_prod_integral {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hpd : PositiveDefinite f)
    (hbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (ξ : Ambient d) (μ : Measure (Ambient d)) [IsProbabilityMeasure μ] :
    let G := fun p : Ambient d × Ambient d ↦
      Complex.exp (-Complex.I * (inner ℝ (p.1 - p.2) ξ : ℂ)) * f (p.1 - p.2)
    Integrable G (μ.prod μ) ∧ (0 : ℂ) ≤ ∫ p, G p ∂μ.prod μ := by
  classical
  let G := fun p : Ambient d × Ambient d ↦
    Complex.exp (-Complex.I * (inner ℝ (p.1 - p.2) ξ : ℂ)) * f (p.1 - p.2)
  let Q := ∫ p, G p ∂μ.prod μ
  have hGcont : Continuous G := by unfold G; fun_prop
  obtain ⟨C,hC⟩ := hbound
  have hGi : Integrable G (μ.prod μ) := by
    refine (integrable_const C).mono' hGcont.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro p
    have hphase : ‖Complex.exp (-Complex.I * (inner ℝ (p.1-p.2) ξ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    change ‖Complex.exp (-Complex.I * (inner ℝ (p.1-p.2) ξ : ℂ)) * f (p.1-p.2)‖ ≤ C
    rw [norm_mul, hphase, one_mul]
    exact hC _
  refine ⟨hGi,?_⟩
  have hdiag (x : Ambient d) : G (x,x) = f 0 := by simp [G]
  have gram (n : ℕ) (x : Fin n → Ambient d) :
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, G (x i,x j) := by
    let a (i : Fin n) := Complex.exp (Complex.I * (inner ℝ (x i) ξ : ℂ))
    have hh := Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mp (hpd n x) a
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply] at hh
    refine hh.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hconj : star (a i) = Complex.exp (-Complex.I * (inner ℝ (x i) ξ : ℂ)) := by
      change star (Complex.exp (Complex.I * (inner ℝ (x i) ξ : ℂ))) = _
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [map_mul]
    calc
      _ = (Complex.exp (-Complex.I * (inner ℝ (x i) ξ : ℂ)) * a j) *
          f (x i-x j) := by rw [hconj]; ring
      _ = _ := by
        dsimp [G,a]
        rw [← Complex.exp_add, inner_sub_left, Complex.ofReal_sub]
        congr 2
        ring
  have hQ (n : ℕ) : 0 ≤ Q + (((n:ℝ)+1)⁻¹ : ℝ) • f 0 := by
    let η := Measure.pi (fun _ : Fin (n+2) ↦ μ)
    have hpair (i j : Fin (n+2)) : Integrable
        (fun x : Fin (n+2) → Ambient d ↦ G (x i,x j)) η := by
      by_cases hj : j = i
      · subst j
        simpa only [hdiag] using (integrable_const (f 0) :
          Integrable (fun _ : Fin (n+2) → Ambient d ↦ f 0) η)
      · exact (iid_pair_eval_measurePreserving μ i j (fun h ↦ hj h.symm)).integrable_comp_of_integrable hGi
    have hint (i j : Fin (n+2)) :
        (∫ x, G (x i,x j) ∂η) = if j=i then f 0 else Q := by
      by_cases hj : j = i
      · subst j
        simp [hdiag]
      · rw [ite_eq_right hj]
        let u := fun x : Fin (n+2) → Ambient d ↦ (x i,x j)
        have hp : MeasurePreserving u η (μ.prod μ) :=
          iid_pair_eval_measurePreserving μ i j (fun h ↦ hj h.symm)
        have hgmap : AEStronglyMeasurable G (Measure.map u η) := by
          rw [hp.map_eq]
          exact hGi.aestronglyMeasurable
        simpa [hp.map_eq, u, Q] using (integral_map hp.measurable.aemeasurable hgmap).symm
    have hi : Integrable (fun x : Fin (n+2) → Ambient d ↦ ∑ i : Fin (n+2),
        ∑ j : Fin (n+2), G (x i,x j)) η :=
      integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hpair i j))
    have hposSum := integral_complex_nonnegative hi (gram (n+2))
    have hrows (i : Fin (n+2)) :
        (∑ j : Fin (n+2), if j=i then f 0 else Q) =
          f 0 + ((n+1:ℕ):ℂ)*Q := by
      let u := fun j : Fin (n+2) ↦ if j=i then f 0 else Q
      change ∑ j : Fin (n+2), u j = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hu : (∑ j ∈ Finset.univ.erase i, u j) = ∑ _j ∈ Finset.univ.erase i, Q :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [hu]
      simp [u,nsmul_eq_mul,add_comm, Finset.card_erase_of_mem]
    have hSum : (∫ x : Fin (n+2) → Ambient d,
        ∑ i : Fin (n+2), ∑ j : Fin (n+2), G (x i,x j) ∂η) =
          ((n+2:ℕ):ℂ) * (f 0 + ((n+1:ℕ):ℂ)*Q) := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hpair i j))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hpair _ j), hint, hrows]
      simp [nsmul_eq_mul, mul_add]
    have hm := hposSum
    rw [hSum] at hm
    let t : ℝ := ((n:ℝ)+2) * ((n:ℝ)+1)
    have ht : 0 < t := by dsimp [t]; positivity
    have htNN : (0:ℂ) ≤ (t⁻¹ : ℝ) := Complex.nonneg_iff.mpr
      ⟨(inv_pos.mpr ht).le, rfl⟩
    have hsc := mul_nonneg htNN hm
    convert hsc using 1
    push_cast
    rw [Complex.real_smul]
    dsimp [t]
    push_cast
    have h1 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (show ((n:ℝ)+1) ≠ 0 by positivity)
    have h2 : ((n:ℂ)+2) ≠ 0 := by exact_mod_cast (show ((n:ℝ)+2) ≠ 0 by positivity)
    field_simp
    ring
  change (0:ℂ) ≤ Q
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht := (tendsto_inv_atTop_zero.comp hN).smul_const (f 0)
  have hlim : Tendsto (fun n : ℕ ↦ Q + (((n:ℝ)+1)⁻¹:ℝ) • f 0) atTop (𝓝 Q) := by
    simpa [Function.comp_def] using tendsto_const_nhds.add ht
  exact (isClosed_Ici : IsClosed (Set.Ici (0:ℂ))).mem_of_tendsto hlim
    (Filter.Eventually.of_forall hQ)

private noncomputable def overlapBall {d : ℕ} (R : ℝ) (z : Ambient d) : Set (Ambient d) :=
  Metric.closedBall 0 R ∩ (fun y ↦ z + y) ⁻¹' Metric.closedBall 0 R

private noncomputable def overlapWeight {d : ℕ} (R : ℝ) (z : Ambient d) : ℝ :=
  (volume : Measure (Ambient d)).real (overlapBall R z) /
    (volume : Measure (Ambient d)).real (Metric.closedBall 0 R)

private theorem real_ball_pos {d : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (volume : Measure (Ambient d)).real (Metric.closedBall 0 R) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Ambient d) hR).ne'
    measure_closedBall_lt_top.ne

private theorem overlapWeight_bounds {d : ℕ} (R : ℝ) (hR : 0 < R) (z : Ambient d) :
    0 ≤ overlapWeight R z ∧ overlapWeight R z ≤ 1 := by
  refine ⟨div_nonneg measureReal_nonneg (real_ball_pos (d:=d) hR).le, ?_⟩
  exact (div_le_one (real_ball_pos (d:=d) hR)).2 (measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne)

private theorem overlapBall_set_measurable {d : ℕ} (R : ℝ) :
    MeasurableSet {p : Ambient d × Ambient d |
      p.2 ∈ Metric.closedBall 0 R ∧ p.1 + p.2 ∈ Metric.closedBall 0 R} := by
  exact (measurable_snd measurableSet_closedBall).inter
    ((continuous_fst.add continuous_snd).measurable measurableSet_closedBall)

private theorem overlapWeight_measurable {d : ℕ} (R : ℝ) :
    Measurable (overlapWeight (d:=d) R) := by
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure (Ambient d)))
    (overlapBall_set_measurable (d:=d) R)
  exact hm.ennreal_toReal.div_const _

private theorem overlapWeight_lower {d : ℕ} (R : ℝ) (hR : 0 < R) (z : Ambient d)
    (hz : ‖z‖ ≤ R) :
    (1 - ‖z‖ / R)^d ≤ overlapWeight R z := by
  have hsub : Metric.closedBall (0 : Ambient d) (R-‖z‖) ⊆ overlapBall R z := by
    intro y hy
    have hyn : ‖y‖ ≤ R-‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    constructor
    · simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖y‖ ≤ R by linarith [norm_nonneg z])
    · change z+y ∈ Metric.closedBall (0 : Ambient d) R
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le z y).trans (by linarith)
  have hvslow : (volume : Measure (Ambient d)).real (Metric.closedBall 0 (R-‖z‖)) ≤
      (volume : Measure (Ambient d)).real (overlapBall R z) :=
    measureReal_mono hsub
      (((measure_mono (μ := (volume : Measure (Ambient d)))
        (show overlapBall R z ⊆ Metric.closedBall 0 R from Set.inter_subset_left)).trans_lt
          measure_closedBall_lt_top).ne)
  have hvol (r : ℝ) (hr : 0 ≤ r) : (volume : Measure (Ambient d)).real (Metric.closedBall 0 r) =
      r^d * (volume : Measure (Ambient d)).real (Metric.closedBall 0 1) := by
    rw [Measure.addHaar_real_closedBall' _ _ hr, finrank_euclideanSpace_fin]
  change _ ≤ _ / (volume : Measure (Ambient d)).real (Metric.closedBall 0 R)
  refine le_trans ?_ (div_le_div_of_nonneg_right hvslow (real_ball_pos (d:=d) hR).le)
  rw [hvol _ (sub_nonneg.mpr hz), hvol _ hR.le]
  have hunit : ((volume : Measure (Ambient d)).real (Metric.closedBall 0 1)) ≠ 0 :=
    (real_ball_pos (d:=d) zero_lt_one).ne'
  have hRne := hR.ne'
  rw [mul_div_mul_right _ _ hunit, ← div_pow, sub_div, div_self hRne]

private theorem integral_difference_overlap {d : ℕ} (R : ℝ) (g : Ambient d → ℂ)
    (hg : Continuous g) (hgi : Integrable g) :
    (∫ y in Metric.closedBall (0 : Ambient d) R,
      ∫ x in Metric.closedBall (0 : Ambient d) R, g (x-y)) =
    ∫ z : Ambient d, ((volume : Measure (Ambient d)).real (overlapBall R z) : ℂ) * g z := by
  let B := Metric.closedBall (0 : Ambient d) R
  let S := {p : Ambient d × Ambient d | p.2 ∈ B ∧ p.1+p.2 ∈ B}
  let H := S.indicator (fun p ↦ g p.1)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hs : MeasurableSet S := overlapBall_set_measurable R
  have hInd : Integrable (B.indicator (fun _ ↦ (1:ℝ))) :=
    (integrable_indicator_iff hB).mpr (integrableOn_const measure_closedBall_lt_top.ne)
  have hHi : Integrable H (volume.prod volume) := by
    refine (hgi.norm.mul_prod hInd).mono'
      (((hg.measurable.comp measurable_fst).indicator hs).aestronglyMeasurable)
      (Filter.Eventually.of_forall ?_)
    intro p
    by_cases hp : p ∈ S
    · have hpb : p.2 ∈ B := hp.1
      simp [H, Set.indicator_of_mem hp, Set.indicator_of_mem hpb]
    · change ‖S.indicator (fun p ↦ g p.1) p‖ ≤ _
      rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hy (y : Ambient d) :
      (∫ z : Ambient d, H (z,y)) =
        B.indicator (fun y ↦ ∫ x in B, g (x-y)) y := by
    by_cases hy' : y ∈ B
    · rw [Set.indicator_of_mem hy']
      have he : (fun z ↦ H (z,y)) =
          fun z ↦ B.indicator (fun x ↦ g (x-y)) (z+y) := by
        funext z
        by_cases hz : z+y ∈ B <;> simp [H,S,hy',hz]
      rw [he, integral_add_right_eq_self, integral_indicator hB]
    · rw [Set.indicator_of_notMem hy']
      have hz (z : Ambient d) : H (z,y) = 0 := by simp [H,S,hy']
      simp [hz]
  have hz (z : Ambient d) :
      (∫ y : Ambient d, H (z,y)) =
        ((volume : Measure (Ambient d)).real (overlapBall R z) : ℂ) * g z := by
    have he : (fun y ↦ H (z,y)) = (overlapBall R z).indicator (fun _ ↦ g z) := rfl
    have hm : MeasurableSet (overlapBall R z) :=
      hB.inter ((continuous_const.add continuous_id : Continuous (fun y : Ambient d ↦ z+y)).measurable hB)
    rw [he, integral_indicator hm, integral_const, Complex.real_smul]
    simp only [Measure.real, Measure.restrict_apply_univ]
  change (∫ y in B, ∫ x in B, g (x-y)) = _
  rw [← integral_indicator hB]
  simp_rw [← hy]
  rw [← integral_prod_symm _ hHi, integral_prod _ hHi]
  simp_rw [hz]

private theorem overlapWeight_tendsto {d : ℕ} (z : Ambient d) :
    Tendsto (fun n : ℕ ↦ overlapWeight ((n:ℝ)+1) z) atTop (𝓝 1) := by
  let R := fun n : ℕ ↦ (n:ℝ)+1
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n ↦ ‖z‖ / R n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hR).const_mul ‖z‖
  have hlo : Tendsto (fun n ↦ (1 - ‖z‖ / R n)^d) atTop (𝓝 1) := by
    have hOne : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (hOne.sub hi).pow d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hR.eventually (eventually_ge_atTop ‖z‖)] with n hn
    exact overlapWeight_lower _ (by dsimp [R]; positivity) z hn
  · exact Filter.Eventually.of_forall
      fun n ↦ (overlapWeight_bounds _ (show 0 < (n:ℝ)+1 by positivity) z).2

private theorem overlap_average_nonneg {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hfi : Integrable f) (hpd : PositiveDefinite f)
    (hbounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (ξ : Ambient d) (R : ℝ) (hR : 0 < R) :
    (0 : ℂ) ≤ ∫ z : Ambient d, (overlapWeight R z : ℂ) *
      (Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * f z) := by
  let B := Metric.closedBall (0 : Ambient d) R
  let b := (volume : Measure (Ambient d)).real B
  let g := fun z : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * f z
  have hb : 0 < b := real_ball_pos hR
  have hgc : Continuous g := by unfold g; fun_prop
  have hgn (z : Ambient d) : ‖g z‖ = ‖f z‖ := by
    have hep : ‖Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    change ‖Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * f z‖ = _
    rw [norm_mul, hep, one_mul]
  have hgi : Integrable g :=
    hfi.norm.mono' hgc.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ (hgn z).le)
  let μ := ((volume : Measure (Ambient d)) B)⁻¹ • volume.restrict B
  have hb₀ : (volume : Measure (Ambient d)) B ≠ 0 :=
    (Metric.measure_closedBall_pos volume (0 : Ambient d) hR).ne'
  have hbtop : (volume : Measure (Ambient d)) B ≠ ⊤ := measure_closedBall_lt_top.ne
  let hμprob : IsProbabilityMeasure μ := ⟨by
    change (((volume : Measure (Ambient d)) B)⁻¹ • volume.restrict B) Set.univ = _
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hb₀ hbtop]⟩
  let _ : IsProbabilityMeasure μ := hμprob
  have hpAux : Integrable (fun p : Ambient d × Ambient d ↦ g (p.1-p.2)) (μ.prod μ) ∧
      (0:ℂ) ≤ ∫ p : Ambient d × Ambient d, g (p.1-p.2) ∂μ.prod μ :=
    @positiveDefinite_modulated_prod_integral d f hc hpd hbounded ξ μ hμprob
  obtain ⟨hpI,hp⟩ := hpAux
  let raw := ∫ y in B, ∫ x in B, g (x-y)
  have hμ (u : Ambient d → ℂ) : (∫ x, u x ∂μ) = ((b⁻¹:ℝ):ℂ) * ∫ x in B, u x := by
    change (∫ x, u x ∂((volume : Measure (Ambient d)) B)⁻¹ • volume.restrict B) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul]
    rfl
  have hnorm : (∫ p : Ambient d × Ambient d, g (p.1-p.2) ∂μ.prod μ) =
      ((b⁻¹:ℝ):ℂ)^2 * raw := by
    rw [integral_prod_symm _ hpI, hμ]
    have he : (fun y : Ambient d ↦ ∫ x, g (x-y) ∂μ) =
        fun y ↦ ((b⁻¹:ℝ):ℂ) * ∫ x in B, g (x-y) := funext (fun y ↦ hμ _)
    rw [he, integral_const_mul, pow_two, mul_assoc]
  have hraw : (0:ℂ) ≤ raw := by
    have hz : (0:ℂ) ≤ ((b^2:ℝ):ℂ) := Complex.nonneg_iff.mpr ⟨sq_nonneg b,rfl⟩
    have hbc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [hnorm] at hp
    have hp' := mul_nonneg hz hp
    rw [Complex.ofReal_pow, Complex.ofReal_inv, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hbc, one_pow, one_mul] at hp'
    exact hp'
  have htrans : raw = ∫ z : Ambient d, ((volume : Measure (Ambient d)).real (overlapBall R z) : ℂ) * g z :=
    integral_difference_overlap R g hgc hgi
  have hIg : (∫ z : Ambient d, (overlapWeight R z : ℂ) * g z) = ((b⁻¹:ℝ):ℂ) * raw := by
    rw [htrans, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    change (((((volume : Measure (Ambient d)).real (overlapBall R z)) / b : ℝ) : ℂ) * g z) = _
    push_cast
    ring
  change (0:ℂ) ≤ ∫ z : Ambient d, (overlapWeight R z : ℂ) * g z
  rw [hIg]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(inv_pos.mpr hb).le,rfl⟩) hraw

theorem angularFourier_nonneg_of_positiveDefinite_compact {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hs : HasCompactSupport f) (hpd : PositiveDefinite f) :
    ∀ ξ, (0 : ℂ) ≤ angularFourier f ξ := by
  intro ξ
  let g := fun z : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * f z
  have hgc : Continuous g := by unfold g; fun_prop
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hs
  have hgn (z : Ambient d) : ‖g z‖ = ‖f z‖ := by
    have hep : ‖Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    change ‖Complex.exp (-Complex.I * (inner ℝ z ξ : ℂ)) * f z‖ = _
    rw [norm_mul, hep, one_mul]
  have hbounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hs.image hc.norm).bddAbove
    refine ⟨max 0 C, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport f
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · have hz : f x = 0 := Function.notMem_support.mp (fun hx' ↦ hx (subset_tsupport f hx'))
      simp [hz]
  let H := fun n : ℕ ↦ fun z : Ambient d ↦ (overlapWeight ((n:ℝ)+1) z : ℂ) * g z
  have hlim : Tendsto (fun n ↦ ∫ z, H n z) atTop (𝓝 (∫ z, g z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖)
    · intro n
      exact (Complex.continuous_ofReal.measurable.comp
        (overlapWeight_measurable _)).mul hgc.measurable |>.aestronglyMeasurable
    · exact hfi.norm
    · intro n
      filter_upwards with z
      obtain ⟨hl,hu⟩ := overlapWeight_bounds ((n:ℝ)+1) (by positivity) z
      simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, hgn]
      exact mul_le_of_le_one_left (norm_nonneg _) hu
    · filter_upwards with z
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (overlapWeight_tendsto z)).mul_const (g z)
      simpa [H, Function.comp_def] using h
  change (0:ℂ) ≤ ∫ z, g z
  exact (isClosed_Ici : IsClosed (Set.Ici (0:ℂ))).mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ overlap_average_nonneg hc hfi hpd hbounded ξ _ (by positivity))

/-- Gaussian smoothing proves genuine spectral integrability before the
unregularized angular mass is evaluated at the origin. -/
theorem angularFourier_integrable_and_integral_of_nonneg {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) (hc₀ : ContinuousAt f 0)
    (hpos : ∀ ξ, (0 : ℂ) ≤ angularFourier f ξ) :
    Integrable (angularFourier f) ∧
      (∫ ξ : Ambient d, angularFourier f ξ) = (((2 * Real.pi)^d : ℝ) : ℂ) * f 0 := by
  let G : Ambient d → ℂ := 𝓕 f
  let T (n : ℕ) : ℝ := (n : ℝ) + 1
  let q (n : ℕ) (w : Ambient d) : ℝ := Real.exp (-(T n)⁻¹ * ‖w‖^2)
  let g (n : ℕ) (w : Ambient d) : ℂ := (q n w : ℂ) * G w
  have hTpos (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hGpos (w : Ambient d) : (0 : ℂ) ≤ G w := by
    simpa only [G, angularFourier_two_pi] using hpos ((2 * Real.pi) • w)
  have hre (w : Ambient d) : 0 ≤ (G w).re := (Complex.nonneg_iff.mp (hGpos w)).1
  have hGc : Continuous G := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hg (n : ℕ) : Integrable (g n) := by
    have hk : Integrable (fun w : Ambient d ↦ (q n w : ℂ)) := by
      simpa [q, Complex.ofReal_exp] using
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
          (b := ((T n : ℂ)⁻¹)) (by simpa using hTpos n) 0 (0 : Ambient d)
    simpa only [g, mul_comm] using hk.bdd_mul (c := ∫ w, ‖f w‖)
      hGc.aestronglyMeasurable (Filter.Eventually.of_forall (Real.norm_fourier_le_integral_norm f))
  let m := fun n w ↦ ENNReal.ofReal (q n w * (G w).re)
  have hmon (w : Ambient d) : Monotone (fun n ↦ m n w) := by
    intro a b hab
    have htab : T a ≤ T b := by dsimp [T]; exact_mod_cast Nat.succ_le_succ hab
    have hi : (T b)⁻¹ ≤ (T a)⁻¹ := inv_anti₀ (hTpos a) htab
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi) (sq_nonneg _))) (hre w))
  have hpt (w : Ambient d) :
      Tendsto (fun n ↦ m n w) atTop (𝓝 (ENNReal.ofReal (G w).re)) := by
    have hinv : Tendsto (fun n ↦ (T n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hT
    have hq : Tendsto (fun n ↦ q n w) atTop (𝓝 1) := by
      simpa [q, Function.comp_def] using
        (Real.continuous_exp.continuousAt.tendsto.comp (hinv.neg.mul_const (‖w‖^2)))
    simpa [m, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hq.mul_const (G w).re)
  have hmMeas (n : ℕ) : AEMeasurable (m n) volume := by
    have hq : Continuous (q n) := by unfold q; fun_prop
    exact (hq.measurable.mul (Complex.continuous_re.comp hGc).measurable).ennreal_ofReal.aemeasurable
  have hmInt n : (∫⁻ w, m n w ∂volume) =
      ENNReal.ofReal ((∫ w, g n w).re) := by
    have hRe : (∫ w, (g n w).re) = (∫ w, g n w).re := by
      simpa only [RCLike.re_eq_complex_re] using integral_re (hg n)
    rw [← hRe]
    have hi : Integrable (fun w ↦ q n w * (G w).re) := by
      simpa [g, Complex.mul_re] using (hg n).re
    simpa [m,g,Complex.mul_re] using
      (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
        fun w ↦ mul_nonneg (Real.exp_pos _).le (hre w))).symm
  have hlim : Tendsto (fun n ↦ ∫ w, g n w) atTop (𝓝 (f 0)) := by
    have hl := (tendsto_gaussian_fourierInv hf 0 hc₀).comp hT
    convert hl using 1
    funext n
    rw [Function.comp_apply, Real.fourierInv_eq']
    simp [g,q,G]
  have hMCT : Tendsto (fun n ↦ ∫⁻ w, m n w ∂volume) atTop
      (𝓝 (∫⁻ w, ENNReal.ofReal (G w).re ∂volume)) :=
    lintegral_tendsto_of_tendsto_of_monotone hmMeas
      (Filter.Eventually.of_forall hmon) (Filter.Eventually.of_forall hpt)
  have hmass : (∫⁻ w, ENNReal.ofReal (G w).re ∂volume) = ENNReal.ofReal (f 0).re := by
    apply tendsto_nhds_unique hMCT
    have heq : (fun n ↦ ∫⁻ w, m n w ∂volume) =
        ENNReal.ofReal ∘ Complex.re ∘ (fun n ↦ ∫ w, g n w) := funext hmInt
    rw [heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp hlim)
  have hnorm (w : Ambient d) : ‖G w‖ = (G w).re := by
    have he : G w = ((G w).re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using (Complex.nonneg_iff.mp (hGpos w)).2.symm
    calc
      _ = ‖((G w).re : ℂ)‖ := congrArg norm he
      _ = _ := by simp [Real.norm_eq_abs, abs_of_nonneg (hre w)]
  have hGi : Integrable G := by
    refine ⟨hGc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [hnorm, hmass]
    exact ENNReal.ofReal_lt_top
  have hGmass : (∫ w, G w) = f 0 := by
    have hi := hf.fourierInv_fourier_eq hGi hc₀
    rw [Real.fourierInv_eq'] at hi
    simpa [G] using hi
  let a : ℝ := 2 * Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : angularFourier f = fun x : Ambient d ↦ G (a⁻¹ • x) := by
    funext x
    have hmul : a • (a⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    simpa only [a, G, angularFourier_two_pi] using
      (congrArg (angularFourier f) hmul).symm
  rw [hA]
  refine ⟨?_, ?_⟩
  · have hh : Integrable G ((volume : Measure (Ambient d)).map (a⁻¹ • ·)) := by
      rw [Measure.map_addHaar_smul _ (inv_ne_zero ha.ne')]
      exact hGi.smul_measure ENNReal.ofReal_ne_top
    have hm' : Measurable (fun x : Ambient d ↦ a⁻¹ • x) :=
      (continuous_const_smul (a⁻¹ : ℝ)).measurable
    exact hh.comp_measurable hm'
  · rw [Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg ha.le _), hGmass, Complex.real_smul]

/-- The spectral side of the actual admissible class on a compact set, in
the manuscript's angular normalization. -/
theorem admissible_angularFourier_spectrum {d : ℕ} {U : Set (Ambient d)}
    {f : Ambient d → ℂ} (hU : IsCompact U) (hf : Admissible U f) :
    (∀ ξ, (0 : ℂ) ≤ angularFourier f ξ) ∧ Integrable (angularFourier f) ∧
      (∫ ξ : Ambient d, angularFourier f ξ) = (((2 * Real.pi)^d : ℝ) : ℂ) * f 0 := by
  have hs : HasCompactSupport f := IsCompact.of_isClosed_subset hU (isClosed_tsupport f) hf.2.2.2
  have hpos := angularFourier_nonneg_of_positiveDefinite_compact hf.1 hs hf.2.1
  exact ⟨hpos, angularFourier_integrable_and_integral_of_nonneg
    (hf.1.integrable_of_hasCompactSupport hs) hf.1.continuousAt hpos⟩

end TuranConvex
