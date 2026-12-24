module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.LineFactor
import TuranConvex.GaussianPositivity
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public section
open Filter MeasureTheory
open scoped Pointwise ComplexOrder Topology
namespace TuranConvex

private theorem positive_on_real_of_transform (u : ℝ → ℂ) (hc : Continuous u) (hi : Integrable u)
    (hp : ∀ t : ℝ, (0:ℂ) ≤ ∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) :
    ∀ (M : ℕ) (x : Fin M → ℝ), (Matrix.of (fun i j ↦ u (x i-x j))).PosSemidef := by
  let e : Ambient 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  let f := fun x : Ambient 1 ↦ u (e x)
  have hinner (x w : Ambient 1) : inner ℝ x w = e w*e x := by
    simp only [PiLp.inner_apply,Fin.sum_univ_one,Real.inner_apply];exact mul_comm _ _
  have hpos (w : Ambient 1) : (0:ℂ) ≤ angularFourier f w := by
    rw [angularFourier]
    convert hp (e w) using 1
    rw [←he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun v : ℝ ↦ u v*Complex.exp (-Complex.I*((e w)*v:ℝ)))]
    apply integral_congr_ae
    filter_upwards with x
    rw [hinner,mul_comm]
  have H := positiveDefinite_of_angularFourier_nonneg_L1 (hc.comp e.continuous)
    ((he.integrable_comp hi.aestronglyMeasurable).mpr hi) hpos
  intro M x
  simpa [f] using H M (fun i ↦ e.symm (x i))

private theorem support_value_bounds {d : ℕ} (K : SymmetricBody d) (θ : Ambient d) (hθ : ‖θ‖=1) :
    let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' (K.1 : Set (Ambient d)))
    0<h ∧ ∀ x ∈ (2:ℝ) • (K.1 : Set (Ambient d)), |inner ℝ θ x| ≤ 2*h := by
  let s := (K.1 : Set (Ambient d))
  let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' s)
  have hb : BddAbove ((fun x : Ambient d ↦ inner ℝ θ x) '' s) :=
    (K.1.isCompact.image (continuous_const.inner continuous_id)).bddAbove
  have hle (x : Ambient d) (hx : x∈s) : inner ℝ θ x ≤ h := le_csSup hb ⟨x,hx,rfl⟩
  have hzero : (0 : Ambient d) ∈ interior s := by
    obtain ⟨x,hx⟩ := K.2.2
    have hn : -x ∈ interior s := by
      apply interior_maximal (t := (fun z : Ambient d ↦ -z) ⁻¹' interior s) (s:=s) ?_ (isOpen_interior.preimage continuous_neg)
      · simpa using hx
      · intro y hy; change y ∈ (K.1 : Set (Ambient d)); simpa using K.2.1 (-y) (interior_subset hy)
    simpa only [midpoint_self_neg] using K.1.convex.interior.midpoint_mem hx hn
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have hmid : (R/2) • θ ∈ s := hball (by rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<R/2),hθ];linarith)
  have hp := hle _ hmid
  rw [inner_smul_right,real_inner_self_eq_norm_sq,hθ] at hp
  constructor
  · change 0<h; simpa using (lt_of_lt_of_le (show 0<R/2 by linarith) (by simpa using hp : R/2 ≤ h))
  · rintro _ ⟨y,hy,rfl⟩
    have hh := hle _ (K.2.1 y hy)
    rw [inner_neg_right] at hh
    rw [inner_smul_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,hle y hy⟩) (by norm_num)

private theorem directional_marginal {d : ℕ} (K : SymmetricBody d) (θ : Ambient d) (hθ : ‖θ‖=1)
    (f : Ambient d → ℂ) (hc : Continuous f) (hs : tsupport f ⊆ (2:ℝ) • (K.1 : Set (Ambient d))) :
    let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' (K.1 : Set (Ambient d)))
    ∃ u : ℝ → ℂ, Continuous u ∧ Integrable u ∧ (∀ x : ℝ, 2≤|x| → u x=0) ∧
      ∀ t : ℝ, (∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) = angularFourier f ((t/h) • θ) := by
  classical
  let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' (K.1 : Set (Ambient d)))
  let D := (2:ℝ) • (K.1 : Set (Ambient d))
  obtain ⟨hh,hb⟩ := support_value_bounds K θ hθ
  change 0<h at hh
  have hD : IsCompact D := K.1.isCompact.smul (2:ℝ)
  have hzero : ∀ x ∉ D, f x=0 := Function.support_subset_iff'.mp ((subset_tsupport f).trans hs)
  let a := LinearIsometry.toSpanSingleton ℝ (Ambient d) hθ
  let V := LinearMap.range a.toLinearMap
  let e : ℝ ≃ₗᵢ[ℝ] ↥V := a.equivRange
  let q : (ℝ × ↥Vᗮ) ≃ₜ Ambient d := (e.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
    ((WithLp.homeomorphProd 2 V Vᗮ).symm.trans V.orthogonalDecomposition.symm.toHomeomorph)
  have hq (p : ℝ × ↥Vᗮ) : q p = p.1 • θ + (p.2:Ambient d) := by
    apply Submodule.orthogonalDecomposition_symm_apply
  have hmp : MeasurePreserving q :=
    V.orthogonalDecomposition.symm.measurePreserving.comp ((WithLp.volume_preserving_toLp V Vᗮ).comp
      (e.measurePreserving.prod (MeasurePreserving.id _)))
  have hV : θ ∈ V := ⟨1,by change (1:ℝ) • θ = θ; simp⟩
  have hproj (r : ℝ) (y : ↥Vᗮ) : inner ℝ θ (q (r,y))=r := by
    rw [hq,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,hθ,
      (V.mem_orthogonal _).mp y.property θ hV];simp
  let A := Prod.snd '' (q.symm '' D)
  have hA : IsCompact A := (hD.image q.symm.continuous).image continuous_snd
  let p := fun r : ℝ ↦ ∫ y : ↥Vᗮ, f (q (r,y))
  have hp : Continuous p := continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ:=volume) hA
    (hc.comp q.continuous).continuousOn (by
      intro r y _ hy;apply hzero;intro hmem;apply hy
      exact ⟨(r,y),⟨q (r,y),hmem,q.symm_apply_apply _⟩,rfl⟩))
  let u := fun s : ℝ ↦ (h:ℂ)*p (h*s)
  have hu : Continuous u := continuous_const.mul (hp.comp (continuous_const.mul continuous_id))
  have hsup : Function.support u ⊆ Set.Icc (-2:ℝ) 2 := by
    intro s hs'
    by_contra hnot
    have hlarge : 2 < |s| := lt_of_not_ge (fun H ↦ hnot (abs_le.mp H))
    apply hs'
    have hz : p (h*s)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with y
      apply hzero; intro hv
      have hi := hb _ hv
      rw [hproj,abs_mul,abs_of_pos hh] at hi
      nlinarith
    simp [u,hz]
  have hout (s : ℝ) (hs' : 2≤|s|) : u s=0 := by
    by_contra H
    have hh' := (hu.isOpen_support.subset_interior_iff.mpr hsup) (show s∈Function.support u from H)
    rw [interior_Icc] at hh'
    exact (not_lt_of_ge hs') (abs_lt.mpr hh')
  have hi : Integrable u := hu.integrable_of_hasCompactSupport ((isCompact_Icc (a:=(-2:ℝ)) (b:=2)).of_isClosed_subset (isClosed_tsupport u)
    (closure_minimal hsup isClosed_Icc))
  refine ⟨u,hu,hi,hout,?_⟩
  intro t
  let ξ := (t/h) • θ
  let G := fun x : Ambient d ↦ Complex.exp (-Complex.I*(inner ℝ x ξ : ℂ))*f x
  have hGc : Continuous G := by dsimp [G];fun_prop
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport
    (hD.of_isClosed_subset (isClosed_tsupport G) (Set.Subset.trans (tsupport_mul_subset_right (f:=fun x : Ambient d ↦ Complex.exp (-Complex.I*(inner ℝ x ξ : ℂ))) (g:=f)) hs))
  let B := fun r : ℝ ↦ p r*Complex.exp (-Complex.I*((t/h)*r:ℝ))
  have hfour : angularFourier f ξ = ∫ r : ℝ, B r := by
    change (∫ x, G x)=_
    rw [← hmp.integral_comp q.toMeasurableEquiv.measurableEmbedding G]
    change (∫ x, (G ∘ q) x ∂(volume.prod volume)) = _
    rw [integral_prod _ ((hmp.integrable_comp hGi.aestronglyMeasurable).mpr hGi)]
    apply integral_congr_ae; filter_upwards with r
    change (∫ y : ↥Vᗮ, G (q (r,y)))=_
    have hprojR (y : ↥Vᗮ) : inner ℝ (q (r,y)) θ = r := (real_inner_comm _ _).trans (hproj r y)
    simp only [G,ξ,inner_smul_right,hprojR]
    rw [integral_const_mul];exact mul_comm _ _
  calc
    (∫ s, u s*Complex.exp (-Complex.I*(t*s:ℝ))) = ∫ s : ℝ,(h:ℂ)*B (h*s) := by
      apply integral_congr_ae;filter_upwards with s
      have heq : t/h*(h*s)=t*s := by field_simp
      simp only [u,B,heq,mul_assoc]
    _ = (h:ℂ)* ((h⁻¹:ℝ) • (∫ r : ℝ, B r)) := by
      rw [integral_const_mul]
      have heq := Measure.integral_comp_smul_of_nonneg volume B h (hR:=hh.le)
      simpa using congrArg (fun v : ℂ ↦ (h:ℂ)*v) heq
    _ = ∫ r : ℝ, B r := by simp [Algebra.smul_def,hh.ne']
    _ = angularFourier f ξ := hfour.symm

/-- For every actual unit direction of a symmetric convex body, the normalized Fourier line
profile is the square of an entire angular transform with the literal half-interval support. -/
theorem actual_directional_entire_factor {d : ℕ} (K : SymmetricBody d) (θ : Ambient d) (hθ : ‖θ‖=1)
    (f : Ambient d → ℂ) (hc : Continuous f) (hs : tsupport f ⊆ (2:ℝ) • (K.1 : Set (Ambient d)))
    (hn : ∀ ξ, (0:ℂ) ≤ angularFourier f ξ) (h0 : angularFourier f 0=1)
    (heven : ∀ ξ, angularFourier f (-ξ)=angularFourier f ξ) :
    let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' (K.1 : Set (Ambient d)))
    let F := fun t : ℝ ↦ angularFourier f ((t/h) • θ)
    0<h ∧ ∃ (g : ℝ → ℂ) (c : ℂ → ℂ), tsupport g ⊆ Set.Icc (-1:ℝ) 1 ∧ MemLp g 2 volume ∧
      (∀ z : ℂ, c z=∫ x : ℝ, g x*Complex.exp (-Complex.I*z*x)) ∧ Differentiable ℂ c ∧ c 0=1 ∧
      (∀ t : ℝ, F t=((‖c t‖^2:ℝ):ℂ)) ∧
      ∀ t : ℝ, F t=((‖(c t+c (-t))/2‖^2+‖(c t-c (-t))/2‖^2:ℝ):ℂ) := by
  let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' (K.1 : Set (Ambient d)))
  obtain ⟨hh,_⟩ := support_value_bounds K θ hθ
  obtain ⟨u,hu,hi,hout,hline⟩ := directional_marginal K θ hθ f hc hs
  have hp := positive_on_real_of_transform u hu hi (fun t ↦ (hline t).symm ▸ hn _)
  have hz : (∫ x : ℝ, u x)=1 := by simpa [h0] using hline 0
  have he (t : ℝ) : (∫ x : ℝ, u x*Complex.exp (-Complex.I*((-t)*x:ℝ))) =
      ∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ)) := by
    rw [hline,hline,neg_div,neg_smul,heven]
  obtain ⟨g,c,hg,hm,hcint,hcd,hcz,hct,hct'⟩ := normalized_entire_line_factor u hu hp hout hz he
  exact ⟨hh,g,c,hg,hm,hcint,hcd,hcz,fun t ↦ (hline t).symm.trans (hct t),
    fun t ↦ (hline t).symm.trans (hct' t)⟩
end TuranConvex

namespace TuranConvex

/-- The genuine normalized directional Fourier restriction of a continuous
density carried by 2K has a compact L¹ line density carried by [-2,2].
The same support value h and angular convention as the directional factor
are retained, with no replacement by an arbitrary bandlimited line. -/
theorem actual_directional_compact_marginal {d : ℕ} (K : SymmetricBody d)
    (θ : Ambient d) (hθ : ‖θ‖ = 1) (f : Ambient d → ℂ)
    (hc : Continuous f) (hs : tsupport f ⊆ (2 : ℝ) • (K.1 : Set (Ambient d))) :
    let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' (K.1 : Set (Ambient d)))
    ∃ u : ℝ → ℂ, Continuous u ∧ Integrable u ∧
      tsupport u ⊆ Set.Icc (-2 : ℝ) 2 ∧
      (∀ x : ℝ, 2 ≤ |x| → u x = 0) ∧
      ∀ t : ℝ, (∫ x : ℝ, u x * Complex.exp (-Complex.I * (t * x : ℝ))) =
        angularFourier f ((t / h) • θ) := by
  dsimp only
  obtain ⟨u, huc, hui, hout, hu⟩ := directional_marginal K θ hθ f hc hs
  refine ⟨u, huc, hui, ?_, hout, hu⟩
  exact closure_minimal (fun x hx => abs_le.mp
    (lt_of_not_ge (fun hx₂ => (Function.mem_support.mp hx) (hout x hx₂))).le)
    isClosed_Icc

end TuranConvex

namespace TuranConvex

/-- The actual normalized projection of Haar measure on K, in the same
angular line coordinates tθ/h as the compact marginal. -/
@[expose] noncomputable def comparePsiLineProbability {d : ℕ}
    (K : SymmetricBody d) (θ : Ambient d) : Measure ℝ :=
  let s := (K.1 : Set (Ambient d))
  let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' s)
  let p := fun x : Ambient d => inner ℝ θ x / h
  Measure.map p (((volume : Measure (Ambient d)) s)⁻¹ •
    (volume : Measure (Ambient d)).restrict s)

/-- The actual projected Haar probability is carried by [-1,1], and its
complex phase integral is literally the normalized indicator Fourier
profile at tθ/h. No extra compact Lebesgue density is assumed. -/
theorem comparePsiLineProbability_spec {d : ℕ} (K : SymmetricBody d)
    (θ : Ambient d) (hθ : ‖θ‖ = 1) :
    let s := (K.1 : Set (Ambient d))
    let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' s)
    let ν := comparePsiLineProbability K θ
    0 < h ∧ IsProbabilityMeasure ν ∧ ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      ∀ t : ℝ, (∫ y : ℝ, Complex.exp (-Complex.I * (t * y : ℝ)) ∂ν) =
        angularFourier (s.indicator (fun _ : Ambient d => (1 : ℂ))) ((t / h) • θ) /
          (((volume : Measure (Ambient d)).real s : ℝ) : ℂ) := by
  classical
  let s := (K.1 : Set (Ambient d))
  let h := sSup ((fun x : Ambient d ↦ inner ℝ θ x) '' s)
  let p : Ambient d → ℝ := fun x => inner ℝ θ x / h
  let μ : Measure (Ambient d) := volume
  let κ : Measure (Ambient d) := (μ s)⁻¹ • μ.restrict s
  let ν : Measure ℝ := Measure.map p κ
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hs : MeasurableSet s := K.1.isCompact.isClosed.measurableSet
  have hp : Continuous p := (continuous_const.inner continuous_id).div_const h
  have hvol₀ : μ s ≠ 0 :=
    ne_of_gt ((isOpen_interior.measure_pos volume K.2.2).trans_le (measure_mono interior_subset))
  have hvolTop : μ s ≠ ⊤ := K.1.isCompact.measure_ne_top
  obtain ⟨hh, htwo⟩ := support_value_bounds K θ hθ
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change Measure.map p κ Set.univ = 1
    rw [Measure.map_apply hp.measurable MeasurableSet.univ, Set.preimage_univ]
    change (((μ s)⁻¹ : ENNReal) • μ.restrict s) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hvol₀ hvolTop]
  have hpI (x : Ambient d) (hx : x ∈ s) : p x ∈ I := by
    have hmem : (2 : ℝ) • x ∈ (2 : ℝ) • s :=
      ⟨x, hx, rfl⟩
    have hb := htwo ((2 : ℝ) • x) hmem
    rw [inner_smul_right, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hb
    have hc : |inner ℝ θ x| ≤ h := by linarith
    have habs : |p x| ≤ 1 := by
      unfold p
      rw [abs_div, abs_of_pos hh]
      exact (div_le_iff₀ hh).mpr (by simpa only [one_mul] using hc)
    exact abs_le.mp habs
  have hcarrier : ν Iᶜ = 0 := by
    have hI : MeasurableSet I := measurableSet_Icc
    change Measure.map p κ Iᶜ = 0
    rw [Measure.map_apply hp.measurable hI.compl]
    change (((μ s)⁻¹ : ENNReal) • μ.restrict s) (p ⁻¹' Iᶜ) = 0
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hI.compl.preimage hp.measurable)]
    have hempty : (p ⁻¹' Iᶜ) ∩ s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.1 (hpI x hx.2)
    rw [hempty, measure_empty, mul_zero]
  change 0 < h ∧ IsProbabilityMeasure ν ∧ ν Iᶜ = 0 ∧ ∀ t : ℝ, _
  refine ⟨hh, hprob, hcarrier, ?_⟩
  intro t
  let e : ℝ → ℂ := fun y => Complex.exp (-Complex.I * (t * y : ℝ))
  let A : Ambient d → ℂ := fun x => Complex.exp (-Complex.I * (inner ℝ x ((t / h) • θ) : ℂ))
  have he : Continuous e := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.ofRealCLM.continuous.comp (continuous_const.mul continuous_id)))
  have hphase (x : Ambient d) : e (p x) = A x := by
    change Complex.exp (-Complex.I * (t * (inner ℝ θ x / h) : ℝ)) =
      Complex.exp (-Complex.I * (inner ℝ x ((t / h) • θ) : ℂ))
    have hlin : t * (inner ℝ θ x / h) = inner ℝ x ((t / h) • θ) := by
      rw [inner_smul_right, real_inner_comm x θ]
      simp only [div_eq_mul_inv]
      ac_rfl
    exact congrArg (fun u : ℝ => Complex.exp (-Complex.I * (u : ℂ))) hlin
  have hFourier : angularFourier (s.indicator (fun _ : Ambient d => (1 : ℂ)))
      ((t / h) • θ) = ∫ x : Ambient d in s, A x := by
    unfold angularFourier
    rw [← integral_indicator hs]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change A x * s.indicator (fun _ : Ambient d => (1 : ℂ)) x = s.indicator A x
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
  change (∫ y : ℝ, e y ∂ν) =
    angularFourier (s.indicator (fun _ : Ambient d => (1 : ℂ))) ((t / h) • θ) /
      ((μ.real s : ℝ) : ℂ)
  calc
    _ = ∫ x : Ambient d, e (p x) ∂κ :=
      integral_map hp.aemeasurable he.aestronglyMeasurable
    _ = ∫ x : Ambient d, A x ∂κ :=
      integral_congr_ae (Filter.Eventually.of_forall hphase)
    _ = ((μ s)⁻¹ : ENNReal).toReal • (∫ x : Ambient d in s, A x ∂μ) :=
      integral_smul_measure A _
    _ = _ := by
      rw [hFourier, ENNReal.toReal_inv, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_inv]
      exact mul_comm _ _

end TuranConvex
