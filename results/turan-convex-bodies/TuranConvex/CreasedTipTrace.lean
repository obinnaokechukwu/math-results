module

public import TuranConvex.CreasedTipPhysicalFibers
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import all TuranConvex.CreasedTipPhysicalFibers
import all TuranConvex.CreasedTipGraphs
import Mathlib.Tactic.Linarith
import all TuranConvex.Interface

/-! # Actual vertical boundary trace and uniform smooth collar -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

private theorem trace_nested_affine_coordinate_add {d : ℕ} (v : Fin d)
    (u : Ambient d) (q : CreaseHorizontal v) (s : ℝ) :
    ((u,(q,0)) : Ambient d × (CreaseHorizontal v × ℝ)) + (0,(0,s)) = (u,(q,s)) := by
  apply Prod.ext
  · change u + 0 = u
    exact add_zero u
  · apply Prod.ext
    · change q + 0 = q
      exact add_zero q
    · change (0 : ℝ) + s = s
      exact zero_add s

private theorem trace_horizontal_projection_add {d : ℕ} (v : Fin d)
    (u : Ambient d) (w : Ambient d × CreaseHorizontal v) :
    (((u,0) : Ambient d × CreaseHorizontal v) + w).2 = w.2 := by
  change 0 + w.2 = w.2
  exact zero_add w.2

/-- A checked physical vertical-derivative trace at the genuine graph. It
uses ordinary t-derivatives of the literal cut-off angular amplitude. -/
noncomputable def creaseTipVerticalTrace {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (G : CreaseHorizontal v → ℝ) (k : ℕ) (u : Ambient d) (q : CreaseHorizontal v) : ℂ :=
  iteratedDeriv k (fun t : ℝ ↦ creaseTipSpatialAmplitude b v p σ χ u (q,t)) (G q)

/-- Actual trace jets on any compact horizontal set strictly inside the
smooth graph region, and the true fixed physical upper collar. The norm
cutoff bound is independent of graph height. No endpoint asymptotic. -/
theorem creaseTipVerticalTrace_joint_control {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v : Fin d) (p : Ambient d)
    (σ : CreaseSignPattern v) (χ : Ambient d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ρ : ℝ) (hρ : 0 < ρ) (hχs : tsupport χ ⊆ Metric.ball p ρ)
    (G : CreaseHorizontal v → ℝ) (O Q : Set (CreaseHorizontal v))
    (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    (hQ : IsCompact Q) (hQO : Q ⊆ O) (k : ℕ) :
    let T := creaseTipVerticalTrace b v p σ χ G k
    ContDiffOn ℝ ∞ (fun z : Ambient d × CreaseHorizontal v ↦ T z.1 z.2)
      (Set.univ ×ˢ O) ∧
    (∀ u : Ambient d, tsupport (T u) ⊆ Metric.closedBall (0 : CreaseHorizontal v) ρ) ∧
    ∀ n : ℕ, ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ambient d, ‖u‖ ≤ R → ∀ q ∈ Q, ‖iteratedFDeriv ℝ n (T u) q‖ ≤ C := by
  classical
  let X := CreaseHorizontal v × ℝ
  let Z := Ambient d × X
  let W := Ambient d × CreaseHorizontal v
  let A := creaseTipSpatialAmplitude b v p σ χ
  let T := creaseTipVerticalTrace b v p σ χ G k
  let F : Z → ℂ := fun z ↦ A z.1 z.2
  let FT : W → ℂ := fun z ↦ T z.1 z.2
  let U : Set W := Set.univ ×ˢ O
  have hU : IsOpen U := isOpen_univ.prod hO
  obtain ⟨hF,_hK,_hSupp,_hA0,_hder⟩ := creaseTipSpatialAmplitude_bounds b v p σ χ hχ hχc
  have hFs : ContDiff ℝ ∞ F := hF
  let V : ℝ →L[ℝ] Z := (ContinuousLinearMap.inr ℝ (Ambient d) X).comp
    (ContinuousLinearMap.inr ℝ (CreaseHorizontal v) ℝ)
  have hV (t : ℝ) : V t = (0,(0,t)) := rfl
  let e : Fin k → Z := fun _ ↦ V 1
  have hVertical (u : Ambient d) (q : CreaseHorizontal v) (t : ℝ) :
      iteratedDeriv k (fun s : ℝ ↦ A u (q,s)) t =
        iteratedFDeriv ℝ k F (u,(q,t)) e := by
    let x₀ : Z := (u,(q,0))
    let F₀ (z : Z) := F (x₀ + z)
    have hF₀ : ContDiff ℝ ∞ F₀ := hFs.comp (contDiff_const.add contDiff_id)
    have hShift (s : ℝ) : x₀ + V s = (u,(q,s)) := by
      rw [hV]
      exact trace_nested_affine_coordinate_add v u q s
    have heq : (fun s : ℝ ↦ A u (q,s)) = F₀ ∘ V := by
      funext s
      change F (u,(q,s)) = F (x₀ + V s)
      rw [hShift]
    have h₁ : iteratedFDeriv ℝ k F₀ (V t) = iteratedFDeriv ℝ k F (u,(q,t)) := by
      rw [show F₀ = fun z ↦ F (x₀ + z) from rfl,iteratedFDeriv_comp_add_left,hShift]
    rw [iteratedDeriv_eq_iteratedFDeriv,heq,V.iteratedFDeriv_comp_right hF₀ t (by simp),h₁]
    rfl
  let D := ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Z) ℂ
  let evLin : D →ₗ[ℝ] ℂ :=
    { toFun := fun f ↦ f e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ev := evLin.mkContinuous (∏ j, ‖e j‖) (fun f ↦ by
    change ‖f e‖ ≤ (∏ j, ‖e j‖) * ‖f‖
    exact (f.le_opNorm e).trans_eq (mul_comm _ _))
  let Graph (z : W) : Z := (z.1,(z.2,G z.2))
  have hFT : FT = fun z ↦ ev (iteratedFDeriv ℝ k F (Graph z)) := by
    funext z
    exact hVertical z.1 z.2 (G z.2)
  have hGraph : ContDiffOn ℝ ∞ Graph U := by
    have hGo : ContDiffOn ℝ ∞ (G ∘ (Prod.snd : W → CreaseHorizontal v)) U :=
      hG.comp contDiffOn_snd (fun _ hz ↦ hz.2)
    exact contDiffOn_fst.prodMk (contDiffOn_snd.prodMk hGo)
  have hDF : ContDiff ℝ ∞ (iteratedFDeriv ℝ k F) :=
    hFs.iteratedFDeriv_right (by simp)
  have hFTOn : ContDiffOn ℝ ∞ FT U := by
    rw [hFT]
    exact (ev.contDiff.comp hDF).contDiffOn.comp hGraph (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨E,_hEvol,hE,hInv⟩ := creaseTipChart_affine_volume b v p σ
  have hHor (q : CreaseHorizontal v) (t : ℝ) :
      ‖q‖ ≤ ‖creaseTipChart b v p σ q t - p‖ := by
    let y := creaseTipChart b v p σ q t
    have hE' : y-p = E (q,t) := by
      change creaseTipChart b v p σ q t - p = _
      rw [← hE (q,t)]
      simp
    have hQ : E.symm (y-p) = (q,t) := by rw [hE',E.symm_apply_apply]
    have ht := (hInv y).2.2.1
    rwa [hQ] at ht
  have hTSupp (u : Ambient d) : tsupport (T u) ⊆ Metric.closedBall 0 ρ := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro q hq
    by_contra hn
    have hzero (t : ℝ) : χ (creaseTipChart b v p σ q t) = 0 := by
      by_contra hh
      have hx := hχs (subset_tsupport χ (Function.mem_support.mpr hh))
      have hlt : ‖creaseTipChart b v p σ q t - p‖ < |ρ| := by
        simpa only [Metric.mem_ball,dist_eq_norm,abs_of_pos hρ] using hx
      apply hn
      rw [Metric.mem_closedBall,dist_zero_right,← abs_of_pos hρ]
      exact ((hHor q t).trans_lt hlt).le
    apply Function.mem_support.mp hq
    change iteratedDeriv k (fun t ↦ A u (q,t)) (G q) = 0
    have hzero' : (fun t ↦ A u (q,t)) = (0 : ℝ → ℂ) := by
      funext t
      simp [A,creaseTipSpatialAmplitude,hzero]
    rw [hzero']
    simp
  refine ⟨hFTOn,hTSupp,?_⟩
  intro n R hR
  let D0 : Set W := Metric.closedBall 0 (2*R) ×ˢ Q
  have hD0 : IsCompact D0 := (isCompact_closedBall _ _).prod hQ
  have hD0U : D0 ⊆ U := fun _ hx ↦ ⟨Set.mem_univ _,hQO hx.2⟩
  let dnorm (z : W) := ‖iteratedFDeriv ℝ n FT z‖
  have hDCont : ContinuousOn dnorm D0 := by
    intro z hz
    have hu := hD0U hz
    have ha : ContDiffAt ℝ ∞ FT z := (hFTOn z hu).contDiffAt (hU.mem_nhds hu)
    exact (((ha.iteratedFDeriv_right (i := n) (m := 0) (by simp)).continuousAt).norm).continuousWithinAt
  obtain ⟨M,hM⟩ := hD0.bddAbove_image hDCont
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro u hu q hq
  have hu' : u ∈ Metric.closedBall (0 : Ambient d) (2*R) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [hu,hR]
  have hnM : dnorm (u,q) ≤ M := hM (Set.mem_image_of_mem dnorm ⟨hu',hq⟩)
  let Inj := LinearIsometry.inr ℝ (Ambient d) (CreaseHorizontal v)
  let L := Inj.toContinuousLinearMap
  let T₀ (z : W) := FT ((u,0) + z)
  have hL (x : CreaseHorizontal v) : L x = (0,x) := rfl
  have hShiftOn : ContDiffOn ℝ ∞ (fun z : W ↦ (u,0) + z) U :=
    (contDiff_const.add contDiff_id).contDiffOn
  have hT₀ : ContDiffOn ℝ ∞ T₀ U :=
    hFTOn.comp hShiftOn (fun z hz ↦ by
      refine ⟨Set.mem_univ _,?_⟩
      change (((u,0) : W) + z).2 ∈ O
      rw [trace_horizontal_projection_add v u z]
      exact hz.2)
  have hDom : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hLoc : L q ∈ U := by
    rw [hL]
    exact ⟨Set.mem_univ _,hQO hq⟩
  have hCompOn : ContDiffOn ℝ ∞ (T₀ ∘ L) (L ⁻¹' U) :=
    hT₀.comp L.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hCompAt : ContDiffAt ℝ n (T₀ ∘ L) q :=
    ((hCompOn q hLoc).contDiffAt (hDom.mem_nhds hLoc)).of_le (by simp)
  have hT₀At : ContDiffAt ℝ n T₀ (L q) :=
    ((hT₀ (L q) hLoc).contDiffAt (hU.mem_nhds hLoc)).of_le (by simp)
  have hDer := L.iteratedFDerivWithin_comp_right hT₀ hU.uniqueDiffOn hDom.uniqueDiffOn
    hLoc (i := n) (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hDom.uniqueDiffOn hCompAt hLoc,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hT₀At hLoc] at hDer
  have hShift (x : CreaseHorizontal v) : (u,0) + L x = (u,x) := by
    rw [hL]
    simp only [Prod.add_def,add_zero,zero_add]
  have hTLeq : T u = T₀ ∘ L := by
    funext x
    change FT (u,x) = FT ((u,0) + L x)
    rw [hShift]
  have hTshift : iteratedFDeriv ℝ n T₀ (L q) = iteratedFDeriv ℝ n FT (u,q) := by
    rw [show T₀ = fun z ↦ FT ((u,0)+z) from rfl,iteratedFDeriv_comp_add_left,hShift]
  change ‖iteratedFDeriv ℝ n (T u) q‖ ≤ max M 0
  rw [hTLeq,hDer,hTshift]
  exact ((iteratedFDeriv ℝ n FT (u,q)).norm_compContinuous_linearIsometry_le
    (fun _ : Fin n ↦ Inj)).trans (hnM.trans (le_max_left _ _))

end TuranConvex
