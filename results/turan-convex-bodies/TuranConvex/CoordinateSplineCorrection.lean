module
public import TuranConvex.CubicSpectrum
import all TuranConvex.CubicSpectrum
import all TuranConvex.Interface
import all TuranConvex.ShiftedCorrection
import Mathlib.MeasureTheory.Integral.Pi
public import TuranConvex.CorrectionClearance

/-! # Physical coordinate-spline correction and its angular spectrum -/

public section
open MeasureTheory
open scoped BigOperators Laplacian
namespace TuranConvex

def coordinateSplineBox {d : ℕ} (h : ℝ) : Set (Ambient d) :=
  {x | ∀ i : Fin d, |x i| ≤ 4 * h}

noncomputable def coordinateSplineWindow {d : ℕ} (h : ℝ) (x : Ambient d) : ℝ :=
  ∏ i : Fin d, splineWindowOne h (x i)

noncomputable def coordinateSplineLaplacian {d : ℕ} (h : ℝ) (x : Ambient d) : ℝ :=
  ∑ i : Fin d, deriv (deriv (splineWindowOne h)) (x i) *
    ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, splineWindowOne h (x j)

noncomputable def coordinateSplineSpectrum {d : ℕ} (h : ℝ) (u : Ambient d) : ℝ :=
  ∏ i : Fin d, Real.sinc (h * u i) ^ 4

theorem coordinateSplineWindow_properties {d : ℕ} (h : ℝ) (hh : 0 < h) :
    let ψ := coordinateSplineWindow (d := d) h
    let D := coordinateSplineLaplacian (d := d) h
    ContDiff ℝ 2 ψ ∧ D = Δ ψ ∧ Continuous D ∧
      tsupport ψ ⊆ coordinateSplineBox h ∧ tsupport D ⊆ coordinateSplineBox h ∧
      Integrable ψ ∧ Integrable D ∧
      ψ 0 = (1 / (3 * h)) ^ d ∧
      D 0 = -ψ 0 * (3 * (d : ℝ) / (4 * h ^ 2)) := by
  let ψ := coordinateSplineWindow (d := d) h
  let D := coordinateSplineLaplacian (d := d) h
  let a := splineWindowOne h
  let a₂ := deriv (deriv a)
  have H := splineWindowOne_properties h hh
  have econt (i : Fin d) : Continuous (fun x : Ambient d => x i) :=
    (EuclideanSpace.proj i).continuous
  have esmooth (i : Fin d) : ContDiff ℝ 2 (fun x : Ambient d => x i)  := by
    exact (show ContDiff ℝ 2 ⇑(EuclideanSpace.proj i : Ambient d →L[ℝ] ℝ) from ContinuousLinearMap.contDiff _)
  have hψ : ContDiff ℝ 2 ψ := contDiff_prod fun i _ => H.1.comp (esmooth i)
  have ha₂ : Continuous a₂ := by
    have H' : ContDiff ℝ 1 (deriv a) := (contDiff_succ_iff_deriv.mp H.1).2.2
    exact H'.continuous_deriv_one
  have hD : Continuous D :=
    continuous_finsetSum _ fun i _ => (ha₂.comp (econt i)).mul
      (continuous_finsetProd _ fun j _ => H.1.continuous.comp (econt j))
  have hΔ : D = Δ ψ := by
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    funext x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ e]
    unfold D coordinateSplineLaplacian
    apply Finset.sum_congr rfl
    intro i hi
    let c : ℝ := ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, a (x j)
    have hLine : (fun t : ℝ => ψ (x + t • e i)) = fun t : ℝ => a (x i + t) * c := by
      funext t
      unfold ψ coordinateSplineWindow
      rw [← Finset.mul_prod_erase _ _ hi]
      congr 1
      · simp [e,a,EuclideanSpace.basisFun_apply]
      · apply Finset.prod_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [e,a,EuclideanSpace.basisFun_apply,hji]
    have hLine' : iteratedDeriv 2 (fun t : ℝ => ψ (x+t • e i)) 0 =
        iteratedFDeriv ℝ 2 ψ x ![e i,e i] := by
      let L : ℝ →L[ℝ] Ambient d := (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
      let g : Ambient d → ℝ := fun y => ψ (x+y)
      have hg : ContDiff ℝ 2 g := hψ.comp (contDiff_const.add contDiff_id)
      have hcomp := L.iteratedFDeriv_comp_right hg (0 : ℝ) (i := 2) le_rfl
      rw [iteratedDeriv_eq_iteratedFDeriv]
      change iteratedFDeriv ℝ 2 (g ∘ L) 0 (fun _ => 1) = _
      rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hLv (t : ℝ) : L t = t • e i := rfl
      simp only [hLv,zero_smul,one_smul]
      unfold g
      rw [iteratedFDeriv_comp_add_left,add_zero]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [← hLine', hLine, iteratedDeriv_mul_const_field, iteratedDeriv_comp_const_add]
    simp [iteratedDeriv_succ,a,c]
  have hbox : IsCompact (coordinateSplineBox (d := d) h) := by
    rw [show coordinateSplineBox (d := d) h =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.pi Set.univ fun _ : Fin d => Set.Icc (-4*h) (4*h)) by
        ext x
        simp [coordinateSplineBox,abs_le,Pi.le_def,forall_and,EuclideanSpace.equiv]]
    exact ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage).mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hone (t : ℝ) (ht : t ∉ Set.Icc (-4*h) (4*h)) : a t = 0 :=
    Function.support_subset_iff'.mp ((subset_tsupport a).trans H.2.1) t ht
  have htwo (t : ℝ) (ht : t ∉ Set.Icc (-4*h) (4*h)) : a₂ t = 0 :=
    Function.support_subset_iff'.mp ((subset_tsupport a₂).trans H.2.2.1) t ht
  have hψS : tsupport ψ ⊆ coordinateSplineBox h := by
    apply closure_minimal _ hbox.isClosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    change ¬ (∀ i : Fin d, |x i| ≤ 4 * h) at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hone _ (fun hmem => (not_le_of_gt hi) (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)))
  have hDS : tsupport D ⊆ coordinateSplineBox h := by
    apply closure_minimal _ hbox.isClosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    change ¬ (∀ i : Fin d, |x i| ≤ 4 * h) at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    have hi' : x i ∉ Set.Icc (-4*h) (4*h) := fun hmem => (not_le_of_gt hi) (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)
    apply Finset.sum_eq_zero
    intro j _
    change a₂ (x j) * (∏ k ∈ (Finset.univ : Finset (Fin d)).erase j, a (x k)) = 0
    by_cases hij : i=j
    · subst j
      rw [htwo _ hi',zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩) (hone _ hi'),mul_zero]
  have hψ0 : ψ 0 = (1 / (3*h)) ^ d := by simp [ψ,coordinateSplineWindow,H.2.2.2.1]
  have hcurv : a₂ 0 = -a 0 * (3 / (4*h^2)) := by
    have H' := H.2.2.2.2
    change -(a₂ 0) = 1 / (4*h^3) at H'
    have H₀ : a 0 = 1 / (3*h) := H.2.2.2.1
    rw [H₀,neg_eq_iff_eq_neg.mp H']
    field_simp [hh.ne']
  have hD0 : D 0 = -ψ 0 * (3 * (d : ℝ) / (4*h^2)) := by
    have hconst (i : Fin d) : a₂ 0 * (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, a 0) =
        -(ψ 0) * (3/(4*h^2)) := by
      have hp : ψ 0 = a 0 * ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, a 0 := by
        unfold ψ coordinateSplineWindow
        simp only [PiLp.zero_apply]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      rw [hcurv,hp]
      ring
    change (∑ i : Fin d, a₂ 0 * ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, a 0) = _
    simp_rw [hconst]
    simp
    ring
  exact ⟨hψ,hΔ,hD,hψS,hDS,
    hψ.continuous.integrable_of_hasCompactSupport (hbox.of_isClosed_subset (isClosed_tsupport _) hψS),
    hD.integrable_of_hasCompactSupport (hbox.of_isClosed_subset (isClosed_tsupport _) hDS),hψ0,hD0⟩

private theorem angularFourier_coordinate_product {d : ℕ} (f : Fin d → ℝ → ℂ)
    (ξ : Ambient d) :
    angularFourier (fun x : Ambient d => ∏ i, f i (x i)) ξ =
      ∏ i, splineAngularFourierOne (f i) (ξ i) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hm : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin d)
  let F (i : Fin d) (x : ℝ) : ℂ :=
    Complex.exp (-Complex.I * (x : ℂ) * (ξ i : ℂ)) * f i x
  unfold angularFourier
  rw [← hm.integral_comp']
  calc
    _ = ∫ x : Fin d → ℝ, ∏ i : Fin d, F i (x i) := by
      congr 1
      funext x
      have hinner : inner ℝ (e x) ξ = ∑ i, x i * ξ i := by
        simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hinner]
      change Complex.exp (-Complex.I * ((∑ i, x i * ξ i : ℝ) : ℂ)) *
        (∏ i, f i (x i)) = _
      push_cast
      rw [Finset.mul_sum]
      rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
      simp [F,mul_assoc]
    _ = ∏ i : Fin d, ∫ x : ℝ, F i x := integral_fintype_prod_volume_eq_prod F
    _ = _ := rfl

private theorem integrable_coordinate_product {d : ℕ} (f : Fin d → ℝ → ℂ)
    (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Ambient d => ∏ i, f i (x i)) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hm : MeasurePreserving e := PiLp.volume_preserving_toLp (Fin d)
  exact (hm.integrable_comp_emb e.measurableEmbedding).1 (Integrable.fintype_prod_dep hf)

theorem coordinateSplineWindow_fourier {d : ℕ} (h : ℝ) (hh : 0 < h) (u : Ambient d) :
    let ψ := coordinateSplineWindow (d := d) h
    let D := coordinateSplineLaplacian (d := d) h
    let W := coordinateSplineSpectrum h u
    W ∈ Set.Icc (0 : ℝ) 1 ∧
    angularFourier (fun x => (ψ x : ℂ)) u = (W : ℂ) ∧
    angularFourier (fun x => (D x : ℂ)) u = ((-‖u‖ ^ 2 * W : ℝ) : ℂ) ∧
    angularFourier (fun x => ((ψ x - D x : ℝ) : ℂ)) u =
      (((1 + ‖u‖ ^ 2) * W : ℝ) : ℂ) := by
  classical
  let a := splineWindowOne h
  let a₂ := deriv (deriv a)
  let ψ := coordinateSplineWindow (d := d) h
  let D := coordinateSplineLaplacian (d := d) h
  let W := coordinateSplineSpectrum h u
  let w := fun i : Fin d => Real.sinc (h*u i)^4
  let f := fun (_ : Fin d) => splineComplexify a
  let fi := fun i j : Fin d => if j=i then splineComplexify a₂ else splineComplexify a
  let Ti := fun i : Fin d => fun x : Ambient d => ∏ j, fi i j (x j)
  have hz (i : Fin d) : 0 ≤ w i := by dsimp [w]; positivity
  have ho (i : Fin d) : w i ≤ 1 := by
    simpa [(show Even (4 : ℕ) by decide).pow_abs,w] using
      pow_le_pow_left₀ (abs_nonneg (Real.sinc (h*u i))) (Real.abs_sinc_le_one (h*u i)) 4
  have h1 (i : Fin d) : splineAngularFourierOne (splineComplexify a) (u i) = (w i : ℂ) :=
    splineWindowOne_angularFourier h hh (u i)
  have hψ : angularFourier (fun x => (ψ x : ℂ)) u = (W : ℂ) := by
    have H := angularFourier_coordinate_product f u
    change angularFourier (fun x => (ψ x : ℂ)) u = _
    have Hx : (fun x : Ambient d => (ψ x : ℂ)) = fun x => ∏ i, f i (x i) := by
      funext x
      exact Complex.ofReal_prod _ _
    rw [Hx,H]
    rw [show W = ∏ j, w j from rfl, Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun i _ => h1 i)
  obtain ⟨ha, _, ha₂⟩ := splineWindowOne_integrable_derivatives h hh
  have hFi (i : Fin d) : Integrable (Ti i) := integrable_coordinate_product (fi i) (fun j => by
    by_cases e : j=i
    · rw [show fi i j = splineComplexify a₂ from ite_eq_left e]
      exact ha₂.ofReal
    · rw [show fi i j = splineComplexify a from ite_eq_right e]
      exact ha.ofReal)
  have hTi (i : Fin d) (x : Ambient d) :
      Ti i x = (a₂ (x i) * ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, a (x j) : ℝ) := by
    unfold Ti
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    · simp [fi,splineComplexify]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [fi,(Finset.mem_erase.mp hj).1,splineComplexify]
  have hTiF (i : Fin d) : angularFourier (Ti i) u =
      -((u i)^2 : ℝ) * (W : ℂ) := by
    rw [show Ti i = (fun x => ∏ j, fi i j (x j)) from rfl, angularFourier_coordinate_product]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [fi, ite_eq_left rfl]
    rw [splineWindowOne_angularFourier_second h hh, h1]
    have H : (∏ j ∈ (Finset.univ : Finset (Fin d)).erase i,
        splineAngularFourierOne (fi i j) (u j)) =
        ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (w j : ℂ) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [fi,(Finset.mem_erase.mp hj).1,h1]
    rw [H, mul_assoc]
    congr 1
    rw [show W = ∏ j, w j from rfl, Complex.ofReal_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hDsum (x : Ambient d) : (D x : ℂ) = ∑ i, Ti i x := by
    simp_rw [hTi]
    exact Complex.ofReal_sum _ _
  have hDF : angularFourier (fun x => (D x : ℂ)) u = ((-‖u‖^2 * W : ℝ) : ℂ) := by
    unfold angularFourier
    simp_rw [hDsum,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => by
      refine (hFi i).bdd_mul (by fun_prop) (c := 1) ?_
      exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp])]
    change (∑ i : Fin d, angularFourier (Ti i) u) = _
    simp_rw [hTiF,← Finset.sum_mul]
    norm_cast
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) u]
    simp [Real.norm_eq_abs,sq_abs,Finset.sum_neg_distrib]
  have H := coordinateSplineWindow_properties (d:=d) h hh
  refine ⟨⟨Finset.prod_nonneg fun i _ => hz i,Finset.prod_le_one₀ (fun i _ => hz i) (fun i _ => ho i)⟩,
    hψ,hDF,?_⟩
  unfold angularFourier at hψ hDF ⊢
  push_cast
  simp_rw [mul_sub]
  rw [integral_sub
    (H.2.2.2.2.2.1.ofReal.bdd_mul (by fun_prop) (c := 1) (Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp]))
    (H.2.2.2.2.2.2.1.ofReal.bdd_mul (by fun_prop) (c := 1) (Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp])),
    hψ,hDF]
  push_cast
  ring

theorem exists_coordinateSpline_clearance {d : ℕ} (U : Set (Ambient d))
    (hU : IsOpen U) (h0 : 0 ∈ U) (q : Ambient d →₀ ℂ)
    (hq : (↑q.support : Set (Ambient d)) ⊆ U) :
    ∃ h > (0 : ℝ),
      (∀ v ∈ insert 0 (↑q.support : Set (Ambient d)),
        (fun x : Ambient d => v + x) '' coordinateSplineBox h ⊆ U) ∧
      ∀ v ∈ q.support, v ≠ 0 →
        0 ∉ (fun x : Ambient d => v + x) '' coordinateSplineBox h := by
  classical
  let S := insert (0 : Ambient d) q.support
  let T := q.support.erase (0 : Ambient d)
  let A : Set (Ambient d) := ⋂ v ∈ S, (fun x => v+x) ⁻¹' U
  let B : Set (Ambient d) := ⋂ v ∈ T, ({-v} : Set (Ambient d))ᶜ
  have hA : IsOpen A := isOpen_biInter_finset fun _ _ =>
    hU.preimage (continuous_const.add continuous_id)
  have hB : IsOpen B := isOpen_biInter_finset fun _ _ => isClosed_singleton.isOpen_compl
  have h0A : (0 : Ambient d) ∈ A := by
    apply Set.mem_iInter₂.mpr
    intro v hv
    change v + 0 ∈ U
    rw [add_zero]
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact h0
    · exact hq hmem
  have h0B : (0 : Ambient d) ∈ B := by
    apply Set.mem_iInter₂.mpr
    intro v hv
    change (0 : Ambient d) ≠ -v
    simpa [eq_comm] using (Finset.mem_erase.mp hv).1
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (hA.inter hB) 0 ⟨h0A,h0B⟩
  let c : ℝ := 4 * ((d : ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  let h := r/(2*c)
  have hh : 0 < h := by unfold h; positivity
  have hcr : c*h < r := by unfold h; rw [show c*(r/(2*c))=r/2 by field_simp]; linarith
  have hbox : coordinateSplineBox (d:=d) h ⊆ A ∩ B := by
    intro x hx
    apply hsub
    rw [Metric.mem_ball,dist_zero_right]
    have hn : ‖x‖^2 = ∑ i : Fin d, (x i)^2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) x]
      simp [Real.norm_eq_abs,sq_abs]
    have hbound : ‖x‖^2 ≤ (d : ℝ) * (4*h)^2 := by
      rw [hn]
      calc
        _ ≤ ∑ _i : Fin d, (4*h)^2 := Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (by positivity : 0 ≤ 4*h)).mpr (hx i)
        _ = _ := by simp
    have hd : (d : ℝ) ≤ ((d : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d, sq_nonneg (d : ℝ)]
    have H := mul_le_mul_of_nonneg_right hd (sq_nonneg (4*h))
    have hb : ‖x‖ ≤ c*h := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le hh.le)).mp
      apply hbound.trans
      unfold c
      nlinarith only [H]
    exact hb.trans_lt hcr
  refine ⟨h,hh,?_,?_⟩
  · intro v hv y hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hv' : v ∈ S := by simpa [S] using hv
    exact Set.mem_iInter₂.mp (hbox hx).1 v hv'
  · intro v hv hv0 H
    obtain ⟨x,hx,he⟩ := H
    have hn := Set.mem_iInter₂.mp (hbox hx).2 v (Finset.mem_erase.mpr ⟨hv0,hv⟩)
    exact hn (Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_right he))

noncomputable def coordinateSplineCorrection {d : ℕ} (h δ : ℝ) (ω : Ambient d)
    (q : Ambient d →₀ ℂ) (x : Ambient d) : ℂ :=
  (δ : ℂ) * Complex.exp (Complex.I * (inner ℝ ω x : ℂ)) *
    ((coordinateSplineWindow h x - coordinateSplineLaplacian h x : ℝ) : ℂ) -
    ∑ v ∈ q.support, q v * Complex.exp (Complex.I * (inner ℝ ω (x - v) : ℂ)) *
      (coordinateSplineWindow h (x-v) : ℂ)

theorem exists_coordinateSplineCorrection_properties {d : ℕ} (U : Set (Ambient d))
    (hU : IsOpen U) (h0 : 0 ∈ U) (q : Ambient d →₀ ℂ)
    (hq : (↑q.support : Set (Ambient d)) ⊆ U) (hmean : 0 < (q 0).re) (ω : Ambient d) :
    ∃ (h δ : ℝ), 0 < h ∧ 0 < δ ∧ δ * (1 + 3 * (d : ℝ) / (4 * h ^ 2)) < (q 0).re ∧
    let g := coordinateSplineCorrection h δ ω q
    Continuous g ∧ HasCompactSupport g ∧ Integrable g ∧ tsupport g ⊆ U ∧
    (g 0).re = coordinateSplineWindow (d := d) h 0 * (δ * (1 + 3 * (d : ℝ) / (4 * h ^ 2)) - (q 0).re) ∧
    (g 0).re < 0 ∧
    ∀ ξ : Ambient d, angularFourier g ξ =
      (coordinateSplineSpectrum h (ξ-ω) : ℂ) *
        ((δ * (1 + ‖ξ-ω‖ ^ 2) : ℝ) -
          ∑ v ∈ q.support, q v * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ))) := by
  classical
  obtain ⟨h,hh,hclear,havoid⟩ := exists_coordinateSpline_clearance U hU h0 q hq
  let ψ := coordinateSplineWindow (d:=d) h
  let D := coordinateSplineLaplacian (d:=d) h
  let W := coordinateSplineSpectrum (d:=d) h
  let R : ℝ := 1 + 3*(d:ℝ)/(4*h^2)
  have hR : 0<R := by unfold R; positivity
  let δ := (q 0).re/(2*R)
  have hδ : 0<δ := by unfold δ; positivity
  have hδR : δ*R<(q 0).re := by
    have he : δ*R=(q 0).re/2 := by unfold δ; field_simp [hR.ne']
    rw [he]
    linarith
  obtain ⟨hcψ,_,hcD,hψS,hDS,hiψ,hiD,hψ0,hD0⟩ :=
    coordinateSplineWindow_properties (d:=d) h hh
  have hψp : 0<ψ 0 := by change 0 < coordinateSplineWindow h (0 : Ambient d); rw [hψ0]; positivity
  let f : Ambient d → ℂ := fun x => (ψ x:ℂ)
  let k : Ambient d → ℂ := fun x => ((ψ x-D x:ℝ):ℂ)
  let m : Ambient d → ℂ := fun x => Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*f x
  let a : Ambient d → ℂ := fun x => (δ:ℂ)*
    (Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*k x)
  let b (v : Ambient d) (x : Ambient d) : ℂ := q v*m (x-v)
  let g := coordinateSplineCorrection h δ ω q
  have hdecomp : g = fun x => a x-∑ v ∈ q.support, b v x := by
    funext x
    unfold g coordinateSplineCorrection a b m k f ψ D
    simp [real_inner_comm,mul_assoc]
  have hfc : Continuous f := Complex.continuous_ofReal.comp hcψ.continuous
  have hkc : Continuous k := Complex.continuous_ofReal.comp (hcψ.continuous.sub hcD)
  have hap : Continuous a := continuous_const.mul ((by fun_prop : Continuous
    (fun x : Ambient d => Complex.exp (Complex.I*(inner ℝ x ω:ℂ)))).mul hkc)
  have hmc : Continuous m := (by fun_prop : Continuous
    (fun x : Ambient d => Complex.exp (Complex.I*(inner ℝ x ω:ℂ)))).mul hfc
  have hgc : Continuous g := by
    rw [hdecomp]
    exact hap.sub (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (hmc.comp (continuous_id.sub continuous_const)))
  have hia : Integrable a := (correction_phase_pos_integrable (hiψ.sub hiD).ofReal ω).const_mul _
  have hib (v : Ambient d) : Integrable (b v) := by
    refine (correction_translated_integrable hiψ.ofReal ω v (q v)).congr ?_
    filter_upwards with x
    change q v * Complex.exp (Complex.I * (inner ℝ (x-v) ω : ℂ)) * (coordinateSplineWindow h (x-v) : ℂ) = _
    unfold b m f ψ
    ring
  have hig : Integrable g := by rw [hdecomp]; exact hia.sub (integrable_finsetSum _ fun v _ => hib v)
  let S := insert (0:Ambient d) q.support
  let C : Set (Ambient d) := ⋃ v ∈ S, (fun x : Ambient d => v+x) '' coordinateSplineBox h
  have hBox : IsCompact (coordinateSplineBox (d:=d) h) := by
    rw [show coordinateSplineBox (d:=d) h =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.pi Set.univ fun _ : Fin d => Set.Icc (-4*h) (4*h)) by
        ext x
        simp [coordinateSplineBox,abs_le,Pi.le_def,forall_and,EuclideanSpace.equiv]]
    exact ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage).mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hC : IsCompact C := S.isCompact_biUnion fun v _ =>
    hBox.image (continuous_const.add continuous_id)
  have hCU : C ⊆ U := by
    intro x hx
    obtain ⟨v,hv,hvx⟩ := Set.mem_iUnion₂.mp hx
    exact hclear v (by simpa [S] using hv) hvx
  have hz {F : Ambient d → ℝ} {x : Ambient d} (hFS : tsupport F ⊆ coordinateSplineBox h)
      (hx : x∉coordinateSplineBox h) : F x=0 :=
    Function.notMem_support.mp fun hm => hx (hFS (subset_tsupport F hm))
  have hgS : tsupport g ⊆ C := by
    apply closure_minimal _ hC.isClosed
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hnot (v : Ambient d) (hv : v∈S) : x-v∉coordinateSplineBox h := fun hxv =>
      hx (Set.mem_iUnion₂.mpr ⟨v,hv,⟨x-v,hxv,by abel⟩⟩)
    have hx0 : x∉coordinateSplineBox h := by simpa using hnot 0 (Finset.mem_insert_self _ _)
    rw [hdecomp]
    change a x - (∑ v ∈ q.support, b v x) = 0
    have ha0 : a x = 0 := by unfold a k ψ D; simp [hz hψS hx0,hz hDS hx0]
    have hs : (∑ v ∈ q.support, b v x)=0 := Finset.sum_eq_zero fun v hv => by
      unfold b m f ψ
      simp [hz hψS (hnot v (Finset.mem_insert_of_mem hv))]
    rw [ha0,hs,sub_self]
  have hsum : (∑ v ∈ q.support, b v 0) = q 0 * (ψ 0:ℂ) := by
    rw [Finset.sum_eq_single (0:Ambient d)]
    · simp [b,m,f]
    · intro v hv hv0
      have hn : 0-v∉coordinateSplineBox h := fun he =>
        havoid v hv hv0 ⟨0-v,he,by abel⟩
      unfold b m f ψ
      rw [hz hψS hn]
      simp
    · intro hv
      unfold b
      rw [Finsupp.notMem_support_iff.mp hv,zero_mul]
  have hg0 : (g 0).re = ψ 0 * (δ*R-(q 0).re) := by
    rw [hdecomp]
    change (a 0 - (∑ v ∈ q.support, b v 0)).re = _
    rw [hsum]
    have he : a 0 = ((δ*(ψ 0-D 0):ℝ):ℂ) := by simp [a,k]
    rw [he]
    change (δ*(ψ 0-D 0):(ℝ)) - (q 0*(ψ 0:ℂ)).re = _
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    change δ*(ψ 0-coordinateSplineLaplacian h 0) - (q 0).re*ψ 0 = _
    rw [hD0]
    unfold R ψ
    ring
  refine ⟨h,δ,hh,hδ,hδR,hgc,hC.of_isClosed_subset (isClosed_tsupport _) hgS,hig,hgS.trans hCU,
    hg0,hg0.trans_lt (mul_neg_of_pos_of_neg hψp (sub_neg.mpr hδR)),?_⟩
  intro ξ
  change angularFourier g ξ = _
  have HF := coordinateSplineWindow_fourier h hh (ξ-ω)
  rw [hdecomp,correction_fourier_sub hia (integrable_finsetSum _ fun v _ => hib v),
    correction_fourier_sum _ (fun v _ => hib v)]
  change angularFourier (fun x => (δ:ℂ)*(Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*k x)) ξ -
    (∑ v ∈ q.support, angularFourier (fun x => q v*m (x-v)) ξ) = _
  simp_rw [correction_fourier_const_mul, angularFourier_translation]
  change (δ:ℂ)*angularFourier (fun x => Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*k x) ξ -
    (∑ v ∈ q.support, q v*(Complex.exp (-Complex.I*(inner ℝ v ξ:ℂ))*
      angularFourier (fun x => Complex.exp (Complex.I*(inner ℝ x ω:ℂ))*f x) ξ)) = _
  simp_rw [angularFourier_modulation]
  change (δ:ℂ)*angularFourier k (ξ-ω) -
    (∑ v ∈ q.support, q v*(Complex.exp (-Complex.I*(inner ℝ v ξ:ℂ))*angularFourier f (ξ-ω))) = _
  have Hk : angularFourier k (ξ-ω) = (((1+‖ξ-ω‖^2)*W (ξ-ω):ℝ):ℂ) := HF.2.2.2
  have Hf : angularFourier f (ξ-ω) = (W (ξ-ω):ℂ) := HF.2.1
  rw [Hk,Hf]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  change _ = (W (ξ-ω):ℂ)*(((δ*(1+‖ξ-ω‖^2):ℝ):ℂ)-
    ∑ v ∈ q.support, q v*Complex.exp (-Complex.I*(inner ℝ v ξ:ℂ)))
  push_cast
  ring
end TuranConvex
