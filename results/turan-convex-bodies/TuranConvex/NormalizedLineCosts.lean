module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.PolarBallMoments
import TuranConvex.SpectralPositivity
import TuranConvex.ActualBallLifts
import TuranConvex.ActualBallCosts
import TuranConvex.OddHarmonicEnergy
import all TuranConvex.AngularMomentDerivatives
import TuranConvex.PlancherelCompatibility
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public section
open MeasureTheory Filter
open scoped FourierTransform ComplexConjugate Topology ENNReal
namespace TuranConvex
private theorem exact_L2_mass {d : ℕ} (u : Lp ℂ 2 (volume : Measure (Ambient d))) :
    ‖u‖^2 = ∫ x : Ambient d, ‖u x‖^2 := by
  have h := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
  have hh : (inner ℂ u u).re = ∫ x : Ambient d, ‖u x‖^2 := by
    rw [L2.inner_def]
    exact h.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]))
  simpa [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow] using hh

private theorem angular_energy_for_integrable {d : ℕ} (u : Ambient d → ℂ)
    (hu : Integrable u) (hu₂ : MemLp u 2 volume) :
    (∫ x : Ambient d, ‖u x‖^2) = (((2*Real.pi)^d)⁻¹) * (∫ ξ : Ambient d, ‖angularFourier u ξ‖^2) := by
  let l := hu₂.toLp u
  let m := (𝓕 l : Lp ℂ 2 volume)
  have h₁ : (∫ x : Ambient d, ‖u x‖^2)=‖l‖^2 := by
    rw [exact_L2_mass]
    apply integral_congr_ae
    filter_upwards [hu₂.coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ ↦ ‖z‖^2) hx.symm
  have h₂ : ‖m‖^2 = ∫ ξ : Ambient d, ‖(𝓕 u : Ambient d → ℂ) ξ‖^2 := by
    rw [exact_L2_mass]
    apply integral_congr_ae
    filter_upwards [(fourier_integrals_eq_L2_ae u hu hu₂).1] with x hx
    exact congrArg (fun z : ℂ ↦ ‖z‖^2) hx.symm
  have hdim : Module.finrank ℝ (Ambient d)=d := by simp [Ambient]
  calc
    _ = ‖l‖^2 := h₁
    _ = ‖m‖^2 := congrArg (fun r : ℝ ↦ r^2) (Lp.norm_fourier_eq l).symm
    _ = ∫ ξ : Ambient d, ‖(𝓕 u : Ambient d → ℂ) ξ‖^2 := h₂
    _ = _ := by
      simp_rw [←angularFourier_two_pi]
      have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Ambient d))
        (fun ξ : Ambient d ↦ ‖angularFourier u ξ‖^2) (2*Real.pi) (hR:=by positivity)
      simpa only [hdim,smul_eq_mul] using H

private noncomputable def angularPhase {d : ℕ} (ξ x : Ambient d) : ℂ :=
  Complex.exp (-Complex.I*(inner ℝ x ξ:ℂ))

private theorem angularPhase_integrable {d : ℕ} (u : Ambient d → ℂ)
    (hu : Integrable u) (ξ : Ambient d) : Integrable (fun x ↦ angularPhase ξ x*u x) := by
  have hc : Continuous (angularPhase ξ) := by unfold angularPhase;fun_prop
  refine hu.norm.mono' (hc.aestronglyMeasurable.mul hu.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  simp [angularPhase,Complex.norm_exp,Complex.mul_re]

private theorem angular_real_spectrum {d : ℕ} (u : Ambient d → ℂ)
    (hu : Integrable u) (ξ : Ambient d) :
    angularFourier (fun x ↦ ((u x).re:ℂ)) ξ =
      (angularFourier u ξ+conj (angularFourier u (-ξ)))/2 := by
  change (∫ x, angularPhase ξ x*((u x).re:ℂ)) =
    ((∫ x, angularPhase ξ x*u x)+conj (∫ x, angularPhase (-ξ) x*u x))/2
  have hi := angularPhase_integrable u hu ξ
  have hin0 := angularPhase_integrable u hu (-ξ)
  have hin : Integrable (fun x ↦ conj (angularPhase (-ξ) x*u x)) :=
    hin0.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hin0.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp)
  rw [←integral_conj,←integral_add hi hin,←integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.re_eq_add_conj, map_mul]
  have H : conj (angularPhase (-ξ) x) = angularPhase ξ x := by
    rw [angularPhase,←Complex.exp_conj,angularPhase]
    congr 1
    simp [inner_neg_right,Complex.conj_I]
  rw [H];ring

private theorem angular_sub_integrable {d : ℕ} (g u : Ambient d → ℂ)
    (hg : Integrable g) (hu : Integrable u) (ξ : Ambient d) :
    angularFourier (g-u) ξ=angularFourier g ξ-angularFourier u ξ := by
  change (∫ x, angularPhase ξ x*(g x-u x)) = (∫ x,angularPhase ξ x*g x)-(∫ x,angularPhase ξ x*u x)
  simp_rw [mul_sub]
  exact integral_sub (angularPhase_integrable g hg ξ) (angularPhase_integrable u hu ξ)

private theorem angular_zero_integral {d : ℕ} (u : Ambient d → ℂ) :
    angularFourier u 0=∫ x : Ambient d,u x := by
  simp [angularFourier]

private theorem real_baseline_energy_subtract {d : ℕ} (a : Ambient d → ℝ)
    (ha : Integrable a) (ha₂ : MemLp a 2 volume) (haS : tsupport a ⊆ polarUnitBall d)
    (ha0 : (∫ x : Ambient d, a x)=1) (hb : 0<polarUnitBallVolume d) :
    let b := polarUnitBallVolume d
    let j := (polarUnitBall d).indicator (fun _ : Ambient d ↦ b⁻¹)
    (b*(∫ x : Ambient d, (a x)^2)) = 1+b*(∫ x : Ambient d, (a x-j x)^2) := by
  let b := polarUnitBallVolume d
  let S := polarUnitBall d
  let j := S.indicator (fun _ : Ambient d ↦ b⁻¹)
  let W := fun x : Ambient d ↦ a x-j x
  have hb' : 0<b := hb
  have hS : IsCompact S := isCompact_closedBall _ _
  have hm := hS.isClosed.measurableSet
  have hja : ∀ x ∉ S, a x=0 := Function.support_subset_iff'.mp ((subset_tsupport a).trans haS)
  have hj : Integrable j := memLp_one_iff_integrable.mp
    (memLp_indicator_const _ hm.nullMeasurableSet _ (Or.inr hS.measure_lt_top.ne))
  have hj₂ : MemLp j 2 volume :=
    memLp_indicator_const _ hm.nullMeasurableSet _ (Or.inr hS.measure_lt_top.ne)
  have hW := ha.sub hj
  have hW₂ := ha₂.sub hj₂
  have hWsq : Integrable (fun x : Ambient d ↦ (W x)^2) :=
    (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW₂
  have h0 : (∫ x : Ambient d, W x)=0 := by
    have vJ : (∫ x : Ambient d, j x)=1 := by
      change (∫ x : Ambient d, S.indicator (fun _ : Ambient d ↦ b⁻¹) x)=1
      rw [integral_indicator_const _ hm]
      change b*b⁻¹=1
      exact mul_inv_cancel₀ hb'.ne'
    simp only [W,integral_sub ha hj,ha0,vJ,sub_self]
  let U := S.indicator (fun _ : Ambient d ↦ (b⁻¹)^2)
  have hU : Integrable U := memLp_one_iff_integrable.mp
    (memLp_indicator_const _ hm.nullMeasurableSet _ (Or.inr hS.measure_lt_top.ne))
  have hUi : (∫ x : Ambient d, U x)=b⁻¹ := by
    change (∫ x : Ambient d, S.indicator (fun _ : Ambient d ↦ (b⁻¹)^2) x)=b⁻¹
    rw [integral_indicator_const _ hm]
    change b*(b⁻¹)^2=b⁻¹
    field_simp
  have hp (x : Ambient d) : (a x)^2=(W x)^2+(2*b⁻¹)*(W x)+U x := by
    by_cases hx : x∈S
    · simp only [W,j,U,Set.indicator_of_mem hx];ring
    · simp [W,j,U,Set.indicator_of_notMem hx,hja x hx]
  have hMass : (∫ x : Ambient d, (a x)^2) = (∫ x : Ambient d, (W x)^2)+b⁻¹ := by
    simp_rw [hp]
    have hWmul : Integrable (fun x : Ambient d ↦ (2*b⁻¹)*W x) := hW.const_mul _
    calc
      _ = (∫ x : Ambient d, W x^2+2*b⁻¹*W x)+(∫ x : Ambient d,U x) := integral_add (hWsq.add hWmul) hU
      _ = _ := by
        have hh : (∫ x : Ambient d, W x^2+2*b⁻¹*W x) = (∫ x : Ambient d,W x^2)+(∫ x : Ambient d,2*b⁻¹*W x) := integral_add hWsq hWmul
        rw [hh,integral_const_mul,h0,mul_zero,add_zero,hUi]
  change b*(∫ x : Ambient d, (a x)^2) = 1+b*(∫ x : Ambient d, (W x)^2)
  rw [hMass,mul_add,mul_inv_cancel₀ hb'.ne',add_comm]

/-- The two literal angular derivative costs for the normalized compact line
factor, together with the true ball baseline's energy subtraction. -/
theorem normalized_compact_line_two_costs {d : ℕ} (hd : 0<d) (i : Fin d)
    (g : ℝ → ℂ) (hgi : Integrable g) (hg : tsupport g ⊆ Set.Icc (-1:ℝ) 1)
    (hc : Differentiable ℂ (fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t)))
    (hzero : (∫ t : ℝ, g t)=1) :
    let c := fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t)
    let ce := fun z : ℂ ↦ (c z+c (-z))/2
    let co := fun z : ℂ ↦ (c z-c (-z))/2
    let E := fun ξ : Ambient d ↦ ce (‖ξ‖:ℂ)
    let O := fun ξ : Ambient d ↦ co (‖ξ‖:ℂ)
    let S := Metric.closedBall (0 : Ambient d) 1
    let b := (volume : Measure (Ambient d)).real S
    let μ := b / (2*Real.pi)^d
    let baseline := angularFourier (S.indicator (fun _ : Ambient d ↦ (b:ℂ)⁻¹))
    let A := fun ξ : Ambient d ↦ (E ξ).re
    let V := fun ξ : Ambient d ↦ (A ξ:ℂ)-baseline ξ
    let e := EuclideanSpace.single i (1:ℝ)
    let φ := fun t : ℝ ↦ baseline (t • e)
    let v := fun t : ℝ ↦ ((ce (t:ℂ)).re:ℂ)-φ t
    MemLp E 2 volume → MemLp O 2 volume →
      ((d:ℝ)+2)^2*‖deriv (deriv v) 0‖^2 ≤
        (4 / ((d:ℝ)*((d:ℝ)+4))) * (μ*(∫ ξ : Ambient d, ‖V ξ‖^2)) ∧
      ‖deriv (fun t : ℝ ↦ co (t:ℂ)) 0‖^2 ≤
        (μ*(∫ ξ : Ambient d, ‖O ξ‖^2))/((d:ℝ)*((d:ℝ)+2)) ∧
      deriv (deriv φ) 0 = -((1/((d:ℝ)+2):ℝ):ℂ) ∧
      μ*(∫ ξ : Ambient d, (A ξ)^2) = 1+μ*(∫ ξ : Ambient d, ‖V ξ‖^2) := by
  let c := fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t)
  let ce := fun z : ℂ ↦ (c z+c (-z))/2
  let co := fun z : ℂ ↦ (c z-c (-z))/2
  let E := fun ξ : Ambient d ↦ ce (‖ξ‖:ℂ)
  let O := fun ξ : Ambient d ↦ co (‖ξ‖:ℂ)
  let S := polarUnitBall d
  let b := polarUnitBallVolume d
  let τ := 2*Real.pi
  let μ := b/τ^d
  let jb := S.indicator (fun _ : Ambient d ↦ (b:ℂ)⁻¹)
  let baseline := angularFourier jb
  let A := fun ξ : Ambient d ↦ (E ξ).re
  let V := fun ξ : Ambient d ↦ (A ξ:ℂ)-baseline ξ
  let e := EuclideanSpace.single i (1:ℝ)
  let φ := fun t : ℝ ↦ baseline (t • e)
  let v := fun t : ℝ ↦ ((ce (t:ℂ)).re:ℂ)-φ t
  change MemLp E 2 volume → MemLp O 2 volume →
    ((d:ℝ)+2)^2*‖deriv (deriv v) 0‖^2 ≤ 4 / ((d:ℝ)*((d:ℝ)+4)) * (μ*(∫ ξ : Ambient d, ‖V ξ‖^2)) ∧
    ‖deriv (fun t : ℝ ↦ co (t:ℂ)) 0‖^2 ≤ (μ*(∫ ξ : Ambient d, ‖O ξ‖^2))/((d:ℝ)*((d:ℝ)+2)) ∧
    deriv (deriv φ) 0 = -((1/((d:ℝ)+2):ℝ):ℂ) ∧
    μ*(∫ ξ : Ambient d, (A ξ)^2) = 1+μ*(∫ ξ : Ambient d, ‖V ξ‖^2)
  intro hE hO
  have hb : 0<b := (probHaar_normalizations hd).1
  have hτ : 0<τ := by dsimp [τ];positivity
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSm := hS.isClosed.measurableSet
  have hJspec (p : ℝ≥0∞) : MemLp jb p volume :=
    memLp_indicator_const _ hSm.nullMeasurableSet _ (Or.inr hS.measure_lt_top.ne)
  have hji : Integrable jb := memLp_one_iff_integrable.mp (hJspec 1)
  have hjs : tsupport jb ⊆ S := closure_minimal Set.support_indicator_subset hS.isClosed
  have hj0 : (∫ x : Ambient d, jb x)=1 := by
    change (∫ x : Ambient d, S.indicator (fun _ : Ambient d ↦ (b:ℂ)⁻¹) x)=1
    rw [integral_indicator_const _ hSm]
    change (b:ℂ)*(b:ℂ)⁻¹=1
    exact mul_inv_cancel₀ (by exact_mod_cast hb.ne')
  have hjsym (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Ambient d) : jb (R x)=jb x := by
    have hR : R x ∈ S ↔ x ∈ S := by
      change R x ∈ Metric.closedBall 0 1 ↔ x ∈ Metric.closedBall 0 1
      simp [Metric.mem_closedBall,dist_zero_right,R.norm_map]
    by_cases hx : x∈S
    · simp only [jb,Set.indicator_of_mem hx,Set.indicator_of_mem (hR.mpr hx)]
    · have hn : R x∉S := fun h ↦ hx (hR.mp h)
      simp only [jb,Set.indicator_of_notMem hx,Set.indicator_of_notMem hn]
  obtain ⟨⟨u,⟨huS,hu2,hui,huF,huEnergy⟩,huSym⟩,hOdd⟩ := actual_even_odd_ball_lifts g hgi hg hc hE hO
  obtain ⟨o,hoS,ho2,hoi,hoF,hoEnergy⟩ := hOdd i
  let ar := fun x : Ambient d ↦ (u x).re
  let a := fun x : Ambient d ↦ (ar x:ℂ)
  let gv := a-jb
  have hai : Integrable a := hui.re.ofReal
  have ha2 : MemLp a 2 volume := hu2.mono
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hu2.re.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simpa [a,ar] using Complex.abs_re_le_norm (u x))
  have hu0 : ∀ x ∉ S, u x=0 := Function.support_subset_iff'.mp ((subset_tsupport u).trans huS)
  have haS : tsupport a ⊆ S := closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ by
    simp [a,ar,hu0 x hx]) hS.isClosed
  have hArS : tsupport ar ⊆ S := closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ by
    simp [ar,hu0 x hx]) hS.isClosed
  have hvS : tsupport gv ⊆ S := closure_minimal (Function.support_subset_iff'.mpr fun x hx ↦ by
    simp [gv,Pi.sub_apply,a,ar,hu0 x hx,jb,Set.indicator_of_notMem hx]) hS.isClosed
  have hvi : Integrable gv := hai.sub hji
  have hv2 : MemLp gv 2 volume := ha2.sub (hJspec 2)
  have hvs (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) : (gv ∘ R)=ᵐ[volume] gv := by
    filter_upwards [huSym R] with x hx
    change u (R x)=u x at hx
    simp [gv,a,ar,hx,hjsym R x]
  have hAF (ξ : Ambient d) : angularFourier a ξ=(A ξ:ℂ) := by
    rw [show a=(fun x ↦ ((u x).re:ℂ)) from rfl,angular_real_spectrum u hui ξ,huF ξ,huF (-ξ)]
    change (E ξ+conj (E (-ξ)))/2=(A ξ:ℂ)
    rw [show E (-ξ)=E ξ by simp [E]]
    exact (Complex.re_eq_add_conj (E ξ)).symm
  have hVF (ξ : Ambient d) : angularFourier gv ξ=V ξ := by
    change angularFourier (a-jb) ξ=V ξ
    rw [angular_sub_integrable a jb hai hji ξ,hAF]
  have hA0 : (∫ x : Ambient d, a x)=1 := by
    rw [←angular_zero_integral a,hAF]
    simp [A,E,ce,c,hzero]
  have hv0 : (∫ x : Ambient d, gv x)=0 := by
    change (∫ x : Ambient d, a x-jb x)=0
    rw [integral_sub hai hji,hA0,hj0,sub_self]
  have hEnV : b*(∫ x : Ambient d, ‖gv x‖^2)=μ*(∫ ξ : Ambient d, ‖V ξ‖^2) := by
    rw [angular_energy_for_integrable gv hvi hv2]
    simp_rw [hVF]
    dsimp [μ,τ]
    ring
  have hEnA : b*(∫ x : Ambient d, ‖a x‖^2)=μ*(∫ ξ : Ambient d, (A ξ)^2) := by
    rw [angular_energy_for_integrable a hai ha2]
    simp_rw [hAF,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    dsimp [μ,τ]
    ring
  have heN : ‖e‖=1 := by simp [e]
  have heTi (t : ℝ) : (t • e) i=t := by simp [e,PiLp.smul_apply]
  have heN' (t : ℝ) : ‖t • e‖=|t| := by rw [norm_smul,heN,Real.norm_eq_abs,mul_one]
  have hev : (fun t : ℝ ↦ angularFourier gv (t • e))=v := by
    funext t
    rw [hVF]
    change (ce (‖t • e‖:ℂ)).re-baseline (t • e)=_
    rw [heN']
    change ((ce ((|t|:ℝ):ℂ)).re:ℂ)-φ t = (ce (t:ℂ)).re-φ t
    by_cases h : 0≤t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),Complex.ofReal_neg]
      simp [ce,add_comm]
  have hod : (fun t : ℝ ↦ angularFourier o (t • e))=(fun t : ℝ ↦ co (t:ℂ)) := by
    funext t
    rw [hoF]
    change ((t • e) i:ℂ)*co (‖t • e‖:ℂ)/(‖t • e‖:ℂ)=_
    rw [heTi,heN']
    rcases lt_trichotomy t 0 with h | h | h
    · have htc : (t:ℂ)≠0 := by exact_mod_cast h.ne
      rw [abs_of_neg h,Complex.ofReal_neg,show co (-(t:ℂ))=-(co (t:ℂ)) by simp [co];ring]
      field_simp
    · simp [h,co]
    · have htc : (t:ℂ)≠0 := by exact_mod_cast h.ne'
      rw [abs_of_pos h];field_simp
  have hdc : Differentiable ℂ c := hc
  have hOddD : Differentiable ℂ co := by unfold co;fun_prop
  have hOddMass := (memLp_oddHarmonic_and_integral_sq hd (fun t : ℝ ↦ co (t:ℂ))
    (show Continuous (fun t : ℝ ↦ co (t:ℂ)) from
      hOddD.continuous.comp Complex.continuous_ofReal) i hO).2
  have hJdd : deriv (deriv φ) 0 = -((1/((d:ℝ)+2):ℝ):ℂ) := by
    have h := ((angularFourier_directional_derivatives jb hji (hS.of_isClosed_subset (isClosed_tsupport _) hjs) e).2 0).deriv
    have hI (x : Ambient d) : inner ℝ x e=x i := by simp [e,EuclideanSpace.inner_single_right]
    change deriv (deriv φ) 0 = _ at h
    rw [h]
    have hh : (∫ x : Ambient d, (-Complex.I*(inner ℝ x e:ℂ))^2 *
        Complex.exp (-Complex.I*(0:ℝ)*(inner ℝ x e:ℂ))*jb x) =
      -((∫ x in S, (x i)^2 : ℝ):ℂ)*(b:ℂ)⁻¹ := by
      rw [←integral_complex_ofReal,←integral_neg,←integral_mul_const,←integral_indicator hSm]
      apply integral_congr_ae;filter_upwards with x
      by_cases hx : x∈S <;> simp [hI,jb,hx,Complex.I_sq,mul_pow]
    change (∫ x : Ambient d, (-Complex.I*(inner ℝ x e:ℂ))^2 *
        Complex.exp (-Complex.I*(0:ℝ)*(inner ℝ x e:ℂ))*jb x) = _
    rw [hh]
    have hiR : (∫ x in S, (x i)^2) = b/((d:ℝ)+2) := by
      have hb := hb
      change ∫ x in polarUnitBall d, (x i)^2 = _
      have hS := integral_coordinate_sq_unitBallProb hd i
      have Hs : unitBallHaarProb d = (((volume : Measure (Ambient d)) S)⁻¹ • volume.restrict S) := rfl
      rw [Hs,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at hS
      change b⁻¹*(∫ x in S, (x i)^2)=_ at hS
      have H := congrArg (fun t : ℝ ↦ b*t) hS
      simpa [←mul_assoc,hb.ne',div_eq_mul_inv] using H
    rw [hiR]
    push_cast
    have hbc : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
    field_simp
  refine ⟨?_,?_,hJdd,?_⟩
  · have h := angular_ball_centered_second_cost hd gv hvi hv2 hvS hvs hv0 i
    change ((d:ℝ)+2)^2*‖deriv (deriv (fun t : ℝ ↦ angularFourier gv (t • e))) 0‖^2 ≤
      4/((d:ℝ)*((d:ℝ)+4))*(b*(∫ x : Ambient d,‖gv x‖^2)) at h
    simpa only [hev,hEnV] using h
  · have h := angular_ball_first_cost hd o hoi ho2 hoS i
    change ‖deriv (fun t : ℝ ↦ angularFourier o (t • e)) 0‖^2 ≤
      b/((d:ℝ)+2)*(∫ x : Ambient d,‖o x‖^2) at h
    rw [hod,hoEnergy,hOddMass] at h
    apply h.trans
    dsimp only [μ,τ,O];apply le_of_eq
    have hdd : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
    have hdp : (d:ℝ)+2≠0 := by positivity
    have hτn : (2*Real.pi)^(d:ℕ)≠0 := pow_ne_zero _ hτ.ne'
    field_simp
  · have haR0 : (∫ x : Ambient d, ar x)=1 := by
      have H : Complex.ofReal (∫ x : Ambient d, ar x)=1 := by
        rw [←integral_complex_ofReal];exact hA0
      exact_mod_cast H
    have Hp := real_baseline_energy_subtract ar hui.re hu2.re hArS haR0 hb
    have hs1 : (∫ x : Ambient d, (ar x)^2)=∫ x : Ambient d, ‖a x‖^2 := by
      simp [a,sq_abs]
    have hs2 : (∫ x : Ambient d, (ar x-S.indicator (fun _ : Ambient d ↦ b⁻¹) x)^2) =
        ∫ x : Ambient d, ‖gv x‖^2 := by
      apply integral_congr_ae;filter_upwards with x
      by_cases hx : x∈S
      · simp [gv,Pi.sub_apply,a,jb,hx,←Complex.ofReal_inv,←Complex.ofReal_sub,sq_abs]
      · simp [gv,Pi.sub_apply,a,jb,hx,sq_abs]
    change b*(∫ x : Ambient d, (ar x)^2)=1+b*(∫ x : Ambient d, (ar x-S.indicator (fun _ : Ambient d ↦ b⁻¹) x)^2) at Hp
    simpa only [hs1,hs2,hEnA,hEnV] using Hp
end TuranConvex
