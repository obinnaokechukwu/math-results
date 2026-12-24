module

public import TuranConvex.CreasedTipPhysicalFibers
public import TuranConvex.VerticalAngularIicIBP
import all TuranConvex.CreasedTipGraphs
import TuranConvex.CreasedTipTrace
import all TuranConvex.CreasedTipTrace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all TuranConvex.CreasedTipPhysicalFibers
import all TuranConvex.Interface

/-! # Repeated vertical expansion of the physical signed-sector contributions -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

private theorem physicalVertical_closed_sector {d : ℕ} (v : Fin d) :
    IsClosed {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j} := by
  rw [show {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j} =
      ⋂ j : CreaseHorizontalIndex v, {q : CreaseHorizontal v | 0 ≤ q j} from by ext q; simp]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : CreaseHorizontalIndex v ↦ ℝ) j)

private theorem physicalVertical_geometry {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ρ r : ℝ) (hρr : ρ ≤ r) (hχs : tsupport χ ⊆ Metric.ball p ρ) :
    let Y := CreaseHorizontal v
    let A := creaseTipSpatialAmplitude b v p σ χ
    ∃ P : Set Y, IsCompact P ∧ P ⊆ Metric.ball (0 : Y) r ∧
      (∀ (u : Ambient d) (q : Y), q ∉ P → (fun t : ℝ ↦ A u (q,t)) = 0) ∧
      (∀ (u : Ambient d) (q : Y), tsupport (fun t : ℝ ↦ A u (q,t)) ⊆ Set.Icc (-ρ) ρ) ∧
      (∀ u : Ambient d, HasCompactSupport (A u)) := by
  classical
  let Y := CreaseHorizontal v
  let X := Y × ℝ
  let Γ (z : X) := creaseTipChart b v p σ z.1 z.2
  let A := creaseTipSpatialAmplitude b v p σ χ
  let D := Γ ⁻¹' tsupport χ
  let P : Set Y := Prod.fst '' D
  obtain ⟨_hAJ,hD,hAS,_hA0,_hDer⟩ := creaseTipSpatialAmplitude_bounds b v p σ χ hχ hχc
  have hDc : IsCompact D := hD
  obtain ⟨W,_hWvol,hw,hW⟩ := creaseTipChart_affine_volume b v p σ
  have hΓsub (z : X) : Γ z - p = W z := by
    change creaseTipChart b v p σ z.1 z.2 - p = _
    rw [← hw z]
    simp
  have hNorm (z : X) : ‖z.1‖ ≤ ‖Γ z-p‖ ∧ |z.2| ≤ ‖Γ z-p‖ := by
    have heq : W.symm (Γ z-p) = z := by rw [hΓsub,W.symm_apply_apply]
    have hh := (hW (Γ z)).2.2
    rwa [heq] at hh
  have hΓBall (z : X) (hz : z ∈ D) : ‖Γ z - p‖ < ρ := by
    have hb : Γ z ∈ Metric.ball p ρ := hχs hz
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hb
  refine ⟨P,hDc.image continuous_fst,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    apply Metric.mem_ball.mpr
    rw [dist_zero_right]
    exact (((hNorm z).1.trans_lt (hΓBall z hz)).trans_le hρr)
  · intro u q hq
    funext t
    have hh : χ (Γ (q,t)) = 0 := by
      by_contra hn
      exact hq ⟨(q,t),subset_tsupport χ (Function.mem_support.mpr hn),rfl⟩
    change (χ (Γ (q,t)) : ℂ) * _ = 0
    rw [hh,Complex.ofReal_zero,zero_mul]
  · intro u q
    apply closure_minimal _ isClosed_Icc
    intro t ht
    have hχnz : χ (Γ (q,t)) ≠ 0 := by
      intro he
      apply Function.mem_support.mp ht
      change (χ (Γ (q,t)) : ℂ) * _ = 0
      rw [he,Complex.ofReal_zero,zero_mul]
    have hb := hΓBall (q,t) (subset_tsupport χ (Function.mem_support.mpr hχnz))
    have hAbs : |t| < ρ := ((hNorm (q,t)).2.trans_lt hb)
    exact ⟨(abs_lt.mp hAbs).1.le,(abs_lt.mp hAbs).2.le⟩
  · intro u
    exact hDc.of_isClosed_subset (isClosed_tsupport _) (hAS u)

private theorem physicalVertical_amplitude_contDiff {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d)
    (p : Ambient d) (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (u : Ambient d) :
    ContDiff ℝ ∞ (creaseTipSpatialAmplitude b v p σ χ u) := by
  let X := CreaseHorizontal v × ℝ
  let Q (q : X) := creaseTipChart b v p σ q.1 q.2
  obtain ⟨W,_hWvol,hW,_hInv⟩ := creaseTipChart_affine_volume b v p σ
  have hQ : Q = fun q : X ↦ p + W q := funext fun q ↦ (hW q).symm
  have hQd : ContDiff ℝ ∞ Q := by
    rw [hQ]
    exact contDiff_const.add W.contDiff
  have hConst : ContDiff ℝ ∞ (fun _ : X ↦ u) := contDiff_const
  have hInner : ContDiff ℝ ∞ (fun q : X ↦ (inner ℝ (Q q) u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hQd.inner ℝ hConst)
  have hCutoff : ContDiff ℝ ∞ (fun q : X ↦ (χ (Q q) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp hQd)
  have hPhase : ContDiff ℝ ∞
      (fun q : X ↦ Complex.exp (-Complex.I * (inner ℝ (Q q) u : ℂ))) :=
    ((contDiff_const (c := -Complex.I)).mul hInner).cexp
  change ContDiff ℝ ∞
    (fun q : X ↦ (χ (Q q) : ℂ) * Complex.exp (-Complex.I * (inner ℝ (Q q) u : ℂ)))
  exact hCutoff.mul hPhase

private theorem physicalVertical_slice_deriv_le {d : ℕ} (v : Fin d)
    (A : CreaseHorizontal v × ℝ → ℂ) (hA : ContDiff ℝ ∞ A)
    (n : ℕ) (q : CreaseHorizontal v) (t : ℝ) :
    ‖iteratedDeriv n (fun s : ℝ ↦ A (q,s)) t‖ ≤ ‖iteratedFDeriv ℝ n A (q,t)‖ := by
  let Y := CreaseHorizontal v
  let X := Y × ℝ
  let V := LinearIsometry.inr ℝ Y ℝ
  let Vi := V.toContinuousLinearMap
  let F (z : X) := A ((q,0)+z)
  have hVi (s : ℝ) : Vi s = (0,s) := rfl
  have hShift (s : ℝ) : (q,0) + Vi s = (q,s) := by
    rw [hVi]
    apply Prod.ext
    · change q + 0 = q
      exact add_zero q
    · change (0 : ℝ) + s = s
      exact zero_add s
  have hF : ContDiff ℝ ∞ F := hA.comp (contDiff_const.add contDiff_id)
  have heq : (fun s : ℝ ↦ A (q,s)) = F ∘ Vi := by
    funext s
    change A (q,s) = A ((q,0)+Vi s)
    rw [hShift]
  have hd : iteratedFDeriv ℝ n F (Vi t) = iteratedFDeriv ℝ n A (q,t) := by
    rw [show F = (fun z ↦ A ((q,0)+z)) from rfl,iteratedFDeriv_comp_add_left,hShift]
  rw [iteratedDeriv_eq_iteratedFDeriv,heq,Vi.iteratedFDeriv_comp_right hF t (by simp),hd]
  change ‖(iteratedFDeriv ℝ n A (q,t)) (fun _ : Fin n ↦ V 1)‖ ≤ _
  simpa only [LinearIsometry.norm_map,norm_one,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ n A (q,t)).le_opNorm (fun _ : Fin n ↦ V 1)

private theorem physicalVertical_graph_integral_integrable {d : ℕ} (v : Fin d)
    (O P : Set (CreaseHorizontal v)) (hO : IsOpen O) (hPO : P ⊆ O)
    (G : CreaseHorizontal v → ℝ) (hG : ContinuousOn G O)
    (F : CreaseHorizontal v × ℝ → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (hOff : ∀ q ∉ P, ∀ t, F (q,t) = 0) :
    Integrable (fun q : CreaseHorizontal v ↦ ∫ t in Set.Iic (G q), F (q,t)) := by
  classical
  let X := CreaseHorizontal v × ℝ
  let gb : CreaseHorizontal v → ℝ := O.piecewise G fun _ ↦ 0
  have hgb : Measurable gb := hG.measurable_piecewise continuousOn_const hO.measurableSet
  let Sg : Set X := {z | z.2 ≤ gb z.1}
  have hSg : MeasurableSet Sg := measurableSet_le measurable_snd (hgb.comp measurable_fst)
  have hi : Integrable (Sg.indicator F) (volume.prod volume) :=
    (hF.integrable_of_hasCompactSupport hFc).indicator hSg
  refine hi.integral_prod_left.congr ?_
  filter_upwards with q
  change (∫ t, Sg.indicator F (q,t)) = ∫ t in Set.Iic (G q), F (q,t)
  rw [← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with t
  by_cases hq : q ∈ P
  · have hEq : ((q,t) : X) ∈ Sg ↔ t ∈ Set.Iic (G q) := by
      change t ≤ O.piecewise G (fun _ ↦ 0) q ↔ t ≤ G q
      rw [O.piecewise_eq_of_mem _ _ (hPO hq)]
    by_cases ht : t ∈ Set.Iic (G q)
    · rw [Set.indicator_of_mem (hEq.mpr ht),Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt hEq.mp ht),Set.indicator_of_notMem ht]
  · by_cases hd : ((q,t) : X) ∈ Sg <;> by_cases ht : t ∈ Set.Iic (G q) <;>
      simp [hd,ht,hOff _ hq]

private theorem physicalVertical_compact_integrable {d : ℕ} (v : Fin d)
    (O P : Set (CreaseHorizontal v)) (hO : IsOpen O) (hPc : IsCompact P) (hPO : P ⊆ O)
    (F : CreaseHorizontal v → ℂ) (hF : ContinuousOn F O)
    (hOff : ∀ q ∉ P, F q = 0) : Integrable F := by
  have hCont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q ∈ O
    · exact hF.continuousAt (hO.mem_nhds hq)
    · have hq' : q ∉ P := mt (fun hp : q ∈ P ↦ hPO hp) hq
      have hs : Pᶜ ∈ 𝓝 q := hPc.isClosed.isOpen_compl.mem_nhds hq'
      apply (continuousAt_const (y := (0 : ℂ)) (x := q)).congr_of_eventuallyEq
      filter_upwards [hs] with x hx
      exact hOff x hx
  apply hCont.integrable_of_hasCompactSupport
  apply hPc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hPc.isClosed
  intro q hq
  by_contra hn
  exact (Function.mem_support.mp hq) (hOff q hn)

private theorem physicalVertical_trace_integrable {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ρ : ℝ) (hρ : 0 < ρ) (hχs : tsupport χ ⊆ Metric.ball p ρ)
    (O P : Set (CreaseHorizontal v)) (hO : IsOpen O) (hP : IsCompact P) (hPO : P ⊆ O)
    (G : CreaseHorizontal v → ℝ) (hG : ContDiffOn ℝ ∞ G O)
    (u : Ambient d) (k : ℕ) (E : ℝ → ℂ) (hE : Continuous E)
    (hAoff : ∀ q ∉ P,
      (fun t : ℝ ↦ creaseTipSpatialAmplitude b v p σ χ u (q,t)) = 0) :
    Integrable (fun q : CreaseHorizontal v ↦ E (G q) *
      creaseTipVerticalTrace b v p σ χ G k u q) := by
  let Y := CreaseHorizontal v
  let T := creaseTipVerticalTrace b v p σ χ G k
  let Z := Ambient d × Y
  let F (z : Z) := T z.1 z.2
  let J (q : Y) : Z := (u,q)
  have hT : ContinuousOn F (Set.univ ×ˢ O) :=
    ((creaseTipVerticalTrace_joint_control b v p σ χ hχ hχc ρ hρ hχs
      G O P hO hG hP hPO k).1).continuousOn
  have hJ : Continuous J := (continuous_const (y := u)).prodMk (continuous_id (X := Y))
  have hJmaps : Set.MapsTo J O (Set.univ ×ˢ O) := fun q hq ↦ ⟨Set.mem_univ u,hq⟩
  have hTfix : ContinuousOn (F ∘ J) O := hT.comp hJ.continuousOn hJmaps
  have hB : ContinuousOn (fun q : Y ↦ E (G q) * T u q) O :=
    (hE.comp_continuousOn hG.continuousOn).mul hTfix
  refine physicalVertical_compact_integrable v O P hO hP hPO _ hB ?_
  intro q hq
  change E (G q) * iteratedDeriv k
    (fun t : ℝ ↦ creaseTipSpatialAmplitude b v p σ χ u (q,t)) (G q) = 0
  rw [hAoff q hq]
  simp

private theorem physicalVertical_sector_bound {d : ℕ} (n : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hχs : tsupport χ ⊆ Metric.ball p ρ)
    (G : CreaseHorizontal v → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : CreaseHorizontal v) r))
    (R : ℝ) (hR : 0 < R) :
    let H := {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j}
    let A := creaseTipSpatialAmplitude b v p σ χ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u : Ambient d, ‖u‖ ≤ R →
      let c := (Complex.I * (L : ℂ))⁻¹
      let E := fun t : ℝ ↦ Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
      ‖(∫ q in H, ∫ t in Set.Iic (G q), E t * A u (q,t)) +
        (∑ k ∈ Finset.range n, c^(k+1) *
          (∫ q in H, E (G q) * creaseTipVerticalTrace b v p σ χ G k u q))‖ ≤ C/L^n := by
  classical
  let Y := CreaseHorizontal v
  let X := Y × ℝ
  let H := {q : Y | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j}
  let O := Metric.ball (0 : Y) r
  let A := creaseTipSpatialAmplitude b v p σ χ
  obtain ⟨P,hP,hPO,hAoff,hSliceSupport,hA⟩ :=
    physicalVertical_geometry b v p σ χ hχ hχc ρ r hρr hχs
  have hAF (u : Ambient d) : ContDiff ℝ ∞ (A u) :=
    physicalVertical_amplitude_contDiff b v p σ χ hχ u
  let Q := P ∩ H
  have hH : IsClosed H := physicalVertical_closed_sector v
  have hQ : IsCompact Q := hP.inter_right hH
  obtain ⟨M,hM,hMB⟩ := (creaseTipSpatialAmplitude_bounds b v p σ χ hχ hχc).2.2.2.2 n R hR
  let C := (ρ - (-ρ)) * M * (volume : Measure Y).real Q
  refine ⟨C,mul_nonneg (mul_nonneg (by linarith only [hρ]) hM) ENNReal.toReal_nonneg,?_⟩
  intro L hL1 u hu
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let c := (Complex.I * (L : ℂ))⁻¹
  let E (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  let I (q : Y) := ∫ t in Set.Iic (G q), E t * A u (q,t)
  let B (k : ℕ) (q : Y) := E (G q) * creaseTipVerticalTrace b v p σ χ G k u q
  let Jsum (q : Y) := ∑ k ∈ Finset.range n, c^(k+1) * B k q
  let Rem (q : Y) := c^n * ∫ t in Set.Iic (G q),
    E t * iteratedDeriv n (fun s : ℝ ↦ A u (q,s)) t
  have hE : Continuous E :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).cexp
  have hDiff (q : Y) : ContDiff ℝ n (fun t : ℝ ↦ A u (q,t)) := by
    let J : ℝ → X := fun t ↦ (q,t)
    have hJ : ContDiff ℝ ∞ J := (contDiff_const (c := q)).prodMk (contDiff_id (E := ℝ))
    exact ((hAF u).comp hJ).of_le (by simp)
  have hComp (q : Y) : HasCompactSupport (fun t : ℝ ↦ A u (q,t)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hSliceSupport u q)
  have hBInt (k : ℕ) : Integrable (B k) :=
    physicalVertical_trace_integrable b v p σ χ hχ hχc ρ hρ hχs O P
      Metric.isOpen_ball hP hPO G hG u k E hE (hAoff u)
  have hIInt : Integrable I := by
    let F (z : X) := E z.2 * A u z
    have hFC : Continuous F := (hE.comp continuous_snd).mul (hAF u).continuous
    have hFS : HasCompactSupport F := (hA u).mul_left
    apply physicalVertical_graph_integral_integrable v O P Metric.isOpen_ball hPO
      G hG.continuousOn F hFC hFS
    intro q hq t
    change E t * A u (q,t) = 0
    rw [show A u (q,t) = 0 from congrFun (hAoff u q hq) t,mul_zero]
  have hJInt : Integrable Jsum :=
    integrable_finsetSum (Finset.range n) (fun k _ ↦ (hBInt k).const_mul (c^(k+1)))
  have hIb (q : Y) : I q + Jsum q = Rem q := by
    have heq := verticalAngular_Iic_iterated_ibp n (fun t ↦ A u (q,t))
      (hDiff q) (hComp q) (G q) L hL
    change I q = -E (G q) * (∑ k ∈ Finset.range n, c^(k+1) *
        iteratedDeriv k (fun t ↦ A u (q,t)) (G q)) + Rem q at heq
    have hSum : E (G q) * (∑ k ∈ Finset.range n, c^(k+1) *
        iteratedDeriv k (fun t ↦ A u (q,t)) (G q)) = Jsum q := by
      unfold Jsum B creaseTipVerticalTrace
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [heq,neg_mul,hSum]
    ring
  have hRpoint (q : Y) : ‖Rem q‖ ≤ (ρ - (-ρ)) * M / L^n := by
    let F (q : Y) (t : ℝ) := A u (q,t)
    have ha : ∀ x ∈ (Set.univ : Set Y), ContDiff ℝ n (F x) := fun x _ ↦ hDiff x
    have hs : ∀ x ∈ (Set.univ : Set Y), tsupport (F x) ⊆ Set.Icc (-ρ) ρ :=
      fun x _ ↦ hSliceSupport u x
    have hz : ∀ x ∈ (Set.univ : Set Y), ∀ t ∈ Set.Icc (-ρ) ρ,
        ‖iteratedDeriv n (F x) t‖ ≤ M := by
      intro x _ t _
      exact (physicalVertical_slice_deriv_le v (A u) (hAF u) n x t).trans (hMB u hu (x,t))
    exact verticalAngular_Iic_remainder_le Set.univ n F (-ρ) ρ M
      (by linarith only [hρ]) hM ha hs hz q (Set.mem_univ q) (G q) L hL
  have hRemoff (q : Y) (hq : q ∉ P) : Rem q = 0 := by
    change c^n * (∫ t in Set.Iic (G q), E t *
      iteratedDeriv n (fun s : ℝ ↦ A u (q,s)) t) = 0
    rw [hAoff u q hq]
    simp
  have hEq : (∫ q in H, Rem q) = ∫ q in Q, Rem q := by
    rw [← integral_indicator hH.measurableSet,← integral_indicator hQ.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hp : q ∈ P
    · by_cases hh : q ∈ H <;> simp [Q,hp,hh]
    · have hz := hRemoff q hp
      by_cases hh : q ∈ H <;> simp [Q,hp,hh,hz]
  have hJsum : (∫ q in H, Jsum q) =
      ∑ k ∈ Finset.range n, c^(k+1) * ∫ q in H, B k q := by
    unfold Jsum
    rw [integral_finsetSum _ (fun k _ ↦ ((hBInt k).const_mul (c^(k+1))).integrableOn)]
    simp_rw [integral_const_mul]
  change ‖(∫ q in H, I q) + (∑ k ∈ Finset.range n, c^(k+1) * ∫ q in H, B k q)‖ ≤ _
  rw [← hJsum, ← integral_add hIInt.integrableOn hJInt.integrableOn]
  simp_rw [hIb]
  rw [hEq]
  calc
    _ ≤ ((ρ - (-ρ)) * M / L^n) * (volume : Measure Y).real Q :=
      norm_setIntegral_le_of_norm_le_const hQ.measure_lt_top (fun q _ ↦ hRpoint q)
    _ = C/L^n := by unfold C; ring

/-- The actual physical upper-tip cutoff after any fixed number of true
one-sided vertical integrations. The horizontal trace integrals remain
unexpanded, and the discarded vertical term has a uniform physical bound. -/
theorem creaseUpperTip_cutoff_vertical_expansion {d : ℕ} (n : ℕ)
    (Φ : Ambient d → ℝ) (b : OrthonormalBasis (Fin d) ℝ (Ambient d))
    (v h : Fin d) (κ a : ℝ) (K : SymmetricBody d) (zUpper : Fin 3 → ℝ)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g)
    (i : Fin 3) (χ : Ambient d → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hρδ : ρ ≤ δ)
    (hχs : tsupport χ ⊆ Metric.ball (creaseSectionPoint b v h a i (zUpper i)) ρ)
    (R : ℝ) (hR : 0 < R) :
    let p := creaseSectionPoint b v h a i (zUpper i)
    let H := {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ u : Ambient d, ‖u‖ ≤ R →
      let ξ := L • b v + u
      let c := (Complex.I * (L : ℂ))⁻¹
      let E := fun t : ℝ ↦ Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
      let T := fun σ k q ↦ iteratedDeriv k
        (fun t : ℝ ↦ creaseTipSpatialAmplitude b v p σ χ u (q,t)) (g i σ q)
      ‖angularFourier (fun w ↦ bodyIndicator (K.1 : Set (Ambient d)) w * (χ w : ℂ)) ξ +
        Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ)) *
          (∑ σ : CreaseSignPattern v, ∑ k ∈ Finset.range n,
            c^(k+1) * (∫ q in H, E (g i σ q) * T σ k q))‖ ≤ C/L^n := by
  classical
  let p := creaseSectionPoint b v h a i (zUpper i)
  let S := CreaseSignPattern v
  let H := {q : CreaseHorizontal v | ∀ j : CreaseHorizontalIndex v, 0 ≤ q j}
  let A (σ : S) := creaseTipSpatialAmplitude b v p σ χ
  have hBounds (σ : S) := physicalVertical_sector_bound n b v p σ χ hχ hχc
    ρ r hρ hρr hχs (g i σ) (hg.smooth i σ) R hR
  choose C hC hBounds using hBounds
  refine ⟨∑ σ : S, C σ,Finset.sum_nonneg (fun σ _ ↦ hC σ),?_⟩
  intro L hL u hu
  let c := (Complex.I * (L : ℂ))⁻¹
  let E (t : ℝ) := Complex.exp (-Complex.I * ((L * t : ℝ) : ℂ))
  let cy := Complex.exp (-Complex.I * ((L * inner ℝ p (b v) : ℝ) : ℂ))
  let I (σ : S) := ∫ q in H, ∫ t in Set.Iic (g i σ q), E t * A σ u (q,t)
  let T (σ : S) := ∑ k ∈ Finset.range n, c^(k+1) *
    (∫ q in H, E (g i σ q) * creaseTipVerticalTrace b v p σ χ (g i σ) k u q)
  have hI (σ : S) : ‖I σ + T σ‖ ≤ C σ/L^n := hBounds σ L hL u hu
  have hPhys := creaseUpperTip_cutoff_fourier_signed_fibers Φ b v h κ a K zUpper r δ g hg
    i χ hχ.continuous hχc ρ hρ hρr hρδ hχs L u
  change angularFourier (fun w ↦ bodyIndicator (K.1 : Set (Ambient d)) w * (χ w : ℂ))
    (L • b v + u) = cy * ∑ σ : S, I σ at hPhys
  change ‖angularFourier (fun w ↦ bodyIndicator (K.1 : Set (Ambient d)) w * (χ w : ℂ))
    (L • b v + u) + cy * (∑ σ : S, T σ)‖ ≤ (∑ σ : S, C σ)/L^n
  have hcy : ‖cy‖ = 1 := by
    rw [show cy = Complex.exp (((-(L*inner ℝ p (b v)) : ℝ) : ℂ) * Complex.I) by
      unfold cy
      push_cast
      ring_nf,Complex.norm_exp_ofReal_mul_I]
  rw [hPhys,← mul_add,← Finset.sum_add_distrib,norm_mul,hcy,one_mul]
  calc
    _ ≤ ∑ σ : S, ‖I σ + T σ‖ := norm_sum_le _ _
    _ ≤ ∑ σ : S, C σ / L^n := Finset.sum_le_sum (fun σ _ ↦ hI σ)
    _ = _ := (Finset.sum_div _ _ _).symm

end TuranConvex
