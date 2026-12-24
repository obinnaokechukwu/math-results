module

public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.ActualBallLifts
import TuranConvex.AngularBallSupport
import TuranConvex.RadialSlices
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.DSlope

/-! # Actual angular ball lifts of finite, possibly singular, complex measures -/

public section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

namespace TuranConvex

private noncomputable def complexMeasureWeight
    (ν : VectorMeasure ℝ ℂ) (s : Set ℝ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).flip (ν s)

private theorem complexMeasureWeight_apply (ν : VectorMeasure ℝ ℂ)
    (s : Set ℝ) (z : ℂ) : complexMeasureWeight ν s z = z * ν s := rfl

private theorem complexMeasureWeight_dominated (ν : VectorMeasure ℝ ℂ) :
    DominatedFinMeasAdditive ν.variation (complexMeasureWeight ν) 1 := by
  refine ⟨fun s t hs ht _ _ hdisj ↦ ?_,fun s _hs hf ↦ ?_⟩
  · ext z
    change z * ν (s ∪ t) = z * ν s + z * ν t
    rw [VectorMeasure.of_union hdisj hs ht, mul_add]
  · rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (fun z ↦ ?_)
    rw [complexMeasureWeight_apply,norm_mul]
    exact (mul_le_mul_of_nonneg_left (VectorMeasure.norm_measure_le_variation hf.ne)
      (norm_nonneg z)).trans_eq (mul_comm _ _)

private theorem complexMeasureWeight_complex_smul (ν : VectorMeasure ℝ ℂ) :
    ∀ (c : ℂ) (s : Set ℝ) (z : ℂ),
      complexMeasureWeight ν s (c • z) = c • complexMeasureWeight ν s z := by
  intro c s z
  simp only [complexMeasureWeight_apply,smul_eq_mul,mul_assoc]

/-- Native dominated set-function integration specialized to an actual
ℂ-valued measure and complex multiplication: the unique continuous L¹
extension of integrating actual indicator masses. -/
noncomputable def complexMeasureIntegral (ν : VectorMeasure ℝ ℂ) (f : ℝ → ℂ) : ℂ :=
  setToFun ν.variation (complexMeasureWeight ν) (complexMeasureWeight_dominated ν) f

/-- The unique continuous complex-linear extension on L¹ of the variation. -/
noncomputable def complexMeasureIntegralL1 (ν : VectorMeasure ℝ ℂ) :
    (Lp ℂ 1 ν.variation) →L[ℂ] ℂ :=
  L1.setToL1' ℂ (complexMeasureWeight_dominated ν) (complexMeasureWeight_complex_smul ν)

theorem complexMeasureIntegral_eq_L1 (ν : VectorMeasure ℝ ℂ) (f : ℝ → ℂ)
    (hf : Integrable f ν.variation) :
    complexMeasureIntegral ν f = complexMeasureIntegralL1 ν (hf.toL1 f) := by
  unfold complexMeasureIntegral complexMeasureIntegralL1
  rw [setToFun_eq (complexMeasureWeight_dominated ν) hf]
  exact L1.setToL1_eq_setToL1' (complexMeasureWeight_dominated ν)
    (complexMeasureWeight_complex_smul ν) _

theorem complexMeasureIntegral_indicator_const (ν : VectorMeasure ℝ ℂ) [IsFiniteMeasure ν.variation]
    {s : Set ℝ} (hs : MeasurableSet s) (z : ℂ) :
    complexMeasureIntegral ν (s.indicator fun _ ↦ z) = z * ν s := by
  unfold complexMeasureIntegral
  rw [setToFun_indicator_const (complexMeasureWeight_dominated ν) hs (measure_ne_top _ _) z]
  exact complexMeasureWeight_apply ν s z

theorem complexMeasureIntegral_add (ν : VectorMeasure ℝ ℂ) {f g : ℝ → ℂ}
    (hf : Integrable f ν.variation) (hg : Integrable g ν.variation) :
    complexMeasureIntegral ν (fun t ↦ f t+g t) =
      complexMeasureIntegral ν f + complexMeasureIntegral ν g :=
  setToFun_add (complexMeasureWeight_dominated ν) hf hg

theorem complexMeasureIntegral_sub (ν : VectorMeasure ℝ ℂ) {f g : ℝ → ℂ}
    (hf : Integrable f ν.variation) (hg : Integrable g ν.variation) :
    complexMeasureIntegral ν (fun t ↦ f t-g t) =
      complexMeasureIntegral ν f - complexMeasureIntegral ν g :=
  setToFun_sub (complexMeasureWeight_dominated ν) hf hg

theorem complexMeasureIntegral_const_mul (ν : VectorMeasure ℝ ℂ) (a : ℂ) (f : ℝ → ℂ) :
    complexMeasureIntegral ν (fun t ↦ a*f t) = a*complexMeasureIntegral ν f :=
  setToFun_smul (complexMeasureWeight_dominated ν) (complexMeasureWeight_complex_smul ν) a f

theorem norm_complexMeasureIntegral_le_integral_norm (ν : VectorMeasure ℝ ℂ) {f : ℝ → ℂ}
    (hf : Integrable f ν.variation) :
    ‖complexMeasureIntegral ν f‖ ≤ ∫ t, ‖f t‖ ∂ν.variation := by
  have h := norm_setToFun_le_toReal (f:=f) (complexMeasureWeight_dominated ν)
    (zero_le_one : (0 : ℝ) ≤ 1)
  rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    hf.norm.aestronglyMeasurable] at h
  simpa only [complexMeasureIntegral,NNReal.coe_mk,one_mul] using h

/-- The argument is Mathlib's complex-measure type (its alias is a vector measure
into ℂ). This is its actual integral, with complex multiplication as the
bilinear pairing and no (2π) in the angular-frequency convention. -/
noncomputable def angularFiniteMeasureTransform
    (ν : MeasureTheory.VectorMeasure ℝ ℂ) (z : ℂ) : ℂ :=
  complexMeasureIntegral ν (fun t : ℝ ↦ Complex.exp (-Complex.I * z * (t : ℂ)))

/-- The finite complex measure is carried by the *closed* unit interval, with
support expressed as a null complement for its total variation. -/
def IsCarriedByUnitInterval (ν : MeasureTheory.VectorMeasure ℝ ℂ) : Prop :=
  ν.variation ((Set.Icc (-1 : ℝ) 1)ᶜ) = 0

private theorem ae_unitInterval_of_complexMeasure_carried (ν : MeasureTheory.VectorMeasure ℝ ℂ)
    (hν : IsCarriedByUnitInterval ν) :
    ∀ᵐ t ∂ν.variation, t ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  exact hν

private theorem complexMeasureIntegral_continuous_bound
    (ν : MeasureTheory.VectorMeasure ℝ ℂ) [IsFiniteMeasure ν.variation]
    (hν : IsCarriedByUnitInterval ν) (f : ℝ → ℂ) (hf : Continuous f)
    (M : ℝ) (_hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ M) :
    Integrable f ν.variation ∧ ‖complexMeasureIntegral ν f‖ ≤ ν.variation.real Set.univ * M := by
  have hba : ∀ᵐ t ∂ν.variation, ‖f t‖ ≤ M :=
    (ae_unitInterval_of_complexMeasure_carried ν hν).mono fun t ht ↦ hb t ht
  have hMInt : Integrable (fun _ : ℝ ↦ M) ν.variation := integrable_const M
  have hInt : Integrable f ν.variation := hMInt.mono' hf.aestronglyMeasurable hba
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ t, ‖f t‖ ∂ν.variation := norm_complexMeasureIntegral_le_integral_norm ν hInt
    _ ≤ ∫ t : ℝ, M ∂ν.variation := integral_mono_ae hInt.norm hMInt hba
    _ = _ := by rw [integral_const,smul_eq_mul]

private noncomputable def finiteMeasureKernel (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * z * (t : ℂ))

private theorem finiteMeasureKernel_remainder_bound
    (z h : ℂ) (t : ℝ) (ht : |t| ≤ 1) (hh : ‖h‖ ≤ 1)
    (hbase : ‖finiteMeasureKernel z t‖ ≤ Real.exp |z.im|) :
    ‖finiteMeasureKernel (z + h) t - finiteMeasureKernel z t -
        h * ((-Complex.I * (t : ℂ)) * finiteMeasureKernel z t)‖
      ≤ Real.exp |z.im| * ‖h‖^2 := by
  let v := -Complex.I * h * (t : ℂ)
  have hv : ‖v‖ ≤ ‖h‖ := by
    simp only [v,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  have hExpr : finiteMeasureKernel (z+h) t =
      finiteMeasureKernel z t * Complex.exp v := by
    unfold finiteMeasureKernel
    rw [← Complex.exp_add]
    congr 1
    unfold v
    ring
  have hFact : finiteMeasureKernel (z+h) t - finiteMeasureKernel z t -
      h * ((-Complex.I * (t : ℂ)) * finiteMeasureKernel z t) =
      finiteMeasureKernel z t * (Complex.exp v - 1 - v) := by
    rw [hExpr]
    unfold v
    ring
  rw [hFact,norm_mul]
  refine mul_le_mul hbase ?_ (norm_nonneg _) (Real.exp_pos _).le
  exact (Complex.norm_exp_sub_one_sub_id_le (hv.trans hh)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)

private theorem finiteMeasureKernel_norm_le (z : ℂ) (t : ℝ) (ht : |t| ≤ 1) :
    ‖finiteMeasureKernel z t‖ ≤ Real.exp |z.im| := by
  rw [finiteMeasureKernel,Complex.norm_exp,Real.exp_le_exp]
  have h : (-Complex.I * z * (t : ℂ)).re = z.im * t := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [h]
  calc
    _ ≤ |z.im * t| := le_abs_self _
    _ = |z.im| * |t| := abs_mul _ _
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) ht

private theorem angularFiniteMeasureTransform_differentiable
    (ν : MeasureTheory.VectorMeasure ℝ ℂ) [IsFiniteMeasure ν.variation]
    (hν : IsCarriedByUnitInterval ν) : Differentiable ℂ (angularFiniteMeasureTransform ν) := by
  intro z
  let K (w : ℂ) := finiteMeasureKernel w
  let D (t : ℝ) := (-Complex.I * (t : ℂ)) * K z t
  let C := ν.variation.real Set.univ
  have hKC (w : ℂ) : Continuous (K w) := by unfold K finiteMeasureKernel; fun_prop
  have hDC : Continuous D := by unfold D; fun_prop
  have hKI (w : ℂ) : Integrable (K w) ν.variation :=
    (complexMeasureIntegral_continuous_bound ν hν (K w) (hKC w)
      (Real.exp |w.im|) (Real.exp_pos _).le
      (fun t ht ↦ finiteMeasureKernel_norm_le w t (abs_le.mpr ht))).1
  have hDI : Integrable D ν.variation :=
    (complexMeasureIntegral_continuous_bound ν hν D hDC
      (Real.exp |z.im|) (Real.exp_pos _).le (fun t ht ↦ by
        change ‖(-Complex.I * (t : ℂ)) * K z t‖ ≤ _
        rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,one_mul,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg _)).trans
          (by simpa only [one_mul] using finiteMeasureKernel_norm_le z t (abs_le.mpr ht)))).1
  let E (h : ℂ) (t : ℝ) := K (z+h) t - K z t - h * D t
  have hEC (h : ℂ) : Continuous (E h) :=
    ((hKC (z+h)).sub (hKC z)).sub (continuous_const.mul hDC)
  have hSplit (h : ℂ) :
      angularFiniteMeasureTransform ν (z+h) - angularFiniteMeasureTransform ν z -
        h • complexMeasureIntegral ν D = complexMeasureIntegral ν (E h) := by
    have hscaled : Integrable (fun t ↦ h * D t) ν.variation := hDI.const_mul h
    have hinner : Integrable (fun t ↦ K (z+h) t - K z t) ν.variation := (hKI (z+h)).sub (hKI z)
    change complexMeasureIntegral ν (K (z+h)) - complexMeasureIntegral ν (K z) -
      h * complexMeasureIntegral ν D = complexMeasureIntegral ν (E h)
    rw [← complexMeasureIntegral_const_mul ν h D]
    unfold E
    rw [complexMeasureIntegral_sub ν hinner hscaled, complexMeasureIntegral_sub ν (hKI (z+h)) (hKI z)]
  have hB : (fun h : ℂ ↦ angularFiniteMeasureTransform ν (z+h) -
      angularFiniteMeasureTransform ν z - h • complexMeasureIntegral ν D) =O[𝓝 0]
        (fun h : ℂ ↦ ‖h‖^2) := by
    refine Asymptotics.IsBigO.of_bound (C * Real.exp |z.im|) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with h hh
    have hh1 : ‖h‖ ≤ 1 := by
      simpa only [dist_zero_right] using (Metric.mem_ball.mp hh).le
    rw [hSplit]
    have hE := (complexMeasureIntegral_continuous_bound ν hν (E h) (hEC h)
      (Real.exp |z.im| * ‖h‖^2)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun t ht ↦
        finiteMeasureKernel_remainder_bound z h t (abs_le.mpr ht) hh1
          (finiteMeasureKernel_norm_le z t (abs_le.mpr ht)))).2
    have hnonneg : 0 ≤ ‖h‖ ^ 2 := sq_nonneg ‖h‖
    simpa only [C,mul_assoc,Real.norm_eq_abs,abs_of_nonneg hnonneg] using hE
  have hd : HasDerivAt (angularFiniteMeasureTransform ν) (complexMeasureIntegral ν D) z :=
    hasDerivAt_iff_isLittleO_nhds_zero.mpr
      (hB.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id (n:=2) (by decide)))
  exact hd.differentiableAt

private theorem finiteMeasureKernel_diffQuot_bound (w : ℂ) (hw : w≠0) (t : ℝ) (ht : |t|≤1) :
    ‖(finiteMeasureKernel w t-finiteMeasureKernel (-w) t)/(2*w)‖ ≤ Real.exp |w.im| := by
  let D : ℂ := -Complex.I*w*t
  let E := fun s : ℝ ↦ Complex.exp (D*s)
  have hc : Continuous E := by unfold E;fun_prop
  have hder (s : ℝ) : HasDerivAt E (D*E s) s := by
    have h := (Complex.hasDerivAt_exp (D*(s:ℂ))).comp (s:ℂ) ((hasDerivAt_id (s:ℂ)).const_mul D)
    simpa [E,Function.comp_def,mul_comm] using h.comp_ofReal
  have hi : IntervalIntegrable (fun s : ℝ ↦ D*E s) volume (-1) 1 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have HF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s) hi
  rw [intervalIntegral.integral_const_mul] at HF
  have heq : (finiteMeasureKernel w t-finiteMeasureKernel (-w) t)/(2*w) =
      (-Complex.I*(t:ℂ)/2)*(∫ s : ℝ in (-1:ℝ)..1, E s) := by
    have hg : finiteMeasureKernel w t-finiteMeasureKernel (-w) t = E 1-E (-1) := by
      simp [finiteMeasureKernel,E,D,Complex.ofReal_neg]
    rw [hg,←HF];dsimp [D];field_simp
  have hInt : ‖∫ s : ℝ in (-1:ℝ)..1, E s‖ ≤ Real.exp |w.im| * 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(-1:ℝ)) (b:=1) (C:=Real.exp |w.im|) ?_).trans ?_
    · intro s hs
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hs
      have hS : |s|≤1 := abs_le.mpr ⟨hs.1.le,hs.2⟩
      have H := finiteMeasureKernel_norm_le w (t*s) (by rw [abs_mul]; nlinarith [mul_le_of_le_one_right (abs_nonneg t) hS])
      simpa [E,D,finiteMeasureKernel,Complex.ofReal_mul,mul_assoc] using H
    · norm_num
  rw [heq,norm_mul,norm_div]
  have hnorm : ‖-Complex.I*(t:ℂ)‖=|t| := by simp
  rw [hnorm,show ‖(2:ℂ)‖=2 by norm_num]
  calc
    _ ≤ |t| / 2*(Real.exp |w.im| * 2) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = Real.exp |w.im| * |t| := by ring
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le ht


/-- Whole-plane analyticity and the type-one bounds needed for the even radial
and odd first-harmonic lifts; no absolute continuity relative to Lebesgue. -/
theorem angularFiniteMeasureTransform_entire_bounds
    (ν : MeasureTheory.VectorMeasure ℝ ℂ) [IsFiniteMeasure ν.variation]
    (hν : IsCarriedByUnitInterval ν) :
    let c := angularFiniteMeasureTransform ν
    let e := fun z : ℂ ↦ (c z + c (-z)) / 2
    let o := fun z : ℂ ↦ (c z - c (-z)) / 2
    let C := ν.variation.real Set.univ
    Differentiable ℂ c ∧
      ∀ z : ℂ, ‖e z‖ ≤ C * Real.exp |z.im| ∧
        ‖dslope o 0 z‖ ≤ C * Real.exp |z.im| := by
  let c := angularFiniteMeasureTransform ν
  let E := fun z : ℂ ↦ (c z + c (-z)) / 2
  let O := fun z : ℂ ↦ (c z - c (-z)) / 2
  let C := ν.variation.real Set.univ
  have hc : Differentiable ℂ c := angularFiniteMeasureTransform_differentiable ν hν
  have hO : Differentiable ℂ O := by unfold O;fun_prop
  have hci (z : ℂ) : Integrable (finiteMeasureKernel z) ν.variation ∧
      ‖c z‖ ≤ C * Real.exp |z.im| :=
    complexMeasureIntegral_continuous_bound ν hν (finiteMeasureKernel z)
      (by unfold finiteMeasureKernel;fun_prop)
      (Real.exp |z.im|) (Real.exp_pos _).le
      (fun t ht ↦ finiteMeasureKernel_norm_le z t (abs_le.mpr ht))
  have hCont : Continuous (dslope O 0) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr (hO 0)
    · exact (continuousAt_dslope_of_ne hz).mpr hO.continuous.continuousAt
  have hOcc : IsClosed {z : ℂ | ‖dslope O 0 z‖ ≤ C * Real.exp |z.im|} :=
    isClosed_le hCont.norm (continuous_const.mul (Real.continuous_exp.comp Complex.continuous_im.abs))
  have hn {z : ℂ} (hz : z ≠ 0) : ‖dslope O 0 z‖ ≤ C * Real.exp |z.im| := by
    let f (t : ℝ) := (finiteMeasureKernel z t - finiteMeasureKernel (-z) t)/(2*z)
    have hFb := (complexMeasureIntegral_continuous_bound ν hν f
      (by unfold f finiteMeasureKernel;fun_prop)
      (Real.exp |z.im|) (Real.exp_pos _).le
      (fun t ht ↦ finiteMeasureKernel_diffQuot_bound z hz t (abs_le.mpr ht))).2
    have hFe : dslope O 0 z = complexMeasureIntegral ν f := by
      rw [dslope_of_ne _ hz]
      simp only [slope,sub_zero,vsub_eq_sub,smul_eq_mul,O,neg_zero,sub_self,zero_div]
      calc
        _ = (c z - c (-z))/(2*z) := by ring
        _ = _ := by
          have hScale : f = fun t ↦ (2*z)⁻¹ *
              (finiteMeasureKernel z t - finiteMeasureKernel (-z) t) := by
            funext t
            unfold f
            rw [div_eq_mul_inv,mul_comm]
          rw [hScale,complexMeasureIntegral_const_mul]
          change (complexMeasureIntegral ν (finiteMeasureKernel z) -
            complexMeasureIntegral ν (finiteMeasureKernel (-z))) / (2*z) =
              (2*z)⁻¹ * complexMeasureIntegral ν
                (fun t ↦ finiteMeasureKernel z t - finiteMeasureKernel (-z) t)
          rw [complexMeasureIntegral_sub ν (hci z).1 (hci (-z)).1,div_eq_mul_inv,mul_comm]
    rw [hFe]
    exact hFb
  have hSub : ({0}ᶜ : Set ℂ) ⊆ {z : ℂ | ‖dslope O 0 z‖ ≤ C * Real.exp |z.im|} :=
    fun _ hz ↦ hn hz
  have hAll := closure_minimal hSub hOcc
  rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at hAll
  refine ⟨hc,fun z ↦ ⟨?_, hAll (Set.mem_univ z)⟩⟩
  change ‖E z‖ ≤ _
  unfold E
  rw [norm_div,show ‖(2 : ℂ)‖ = 2 by norm_num,div_le_iff₀ (by norm_num)]
  have hneg := (hci (-z)).2
  rw [Complex.neg_im,abs_neg] at hneg
  exact (norm_add_le _ _).trans (by linarith [(hci z).2])

/-- The actual even transform with finite weighted radial square norm
has a literal unit-ball-supported inverse Fourier profile. -/
theorem finiteComplexMeasure_even_angular_ball_lift {d : ℕ}
    (ν : MeasureTheory.VectorMeasure ℝ ℂ) [IsFiniteMeasure ν.variation]
    (hν : IsCarriedByUnitInterval ν)
    (he : Function.Even (fun t : ℝ ↦ angularFiniteMeasureTransform ν (t : ℂ)))
    (h₂ : MemLp (fun ξ : Ambient d ↦ angularFiniteMeasureTransform ν (‖ξ‖ : ℂ))
      2 volume) :
    let E := fun ξ : Ambient d ↦ angularFiniteMeasureTransform ν (‖ξ‖ : ℂ)
    ∃ u : Ambient d → ℂ, tsupport u ⊆ Metric.closedBall 0 1 ∧ MemLp u 2 volume ∧
      Integrable u ∧ (∀ ξ, angularFourier u ξ = E ξ) ∧
      (∫ x : Ambient d, ‖u x‖^2) = ((2 * Real.pi)^d)⁻¹ * (∫ ξ : Ambient d, ‖E ξ‖^2) ∧
      ∀ R : Ambient d ≃ₗᵢ[ℝ] Ambient d, (u ∘ R) =ᵐ[volume] u := by
  let c := angularFiniteMeasureTransform ν
  let e := fun z : ℂ ↦ (c z+c (-z))/2
  let E₀ := fun ξ : Ambient d ↦ e (‖ξ‖ : ℂ)
  let E := fun ξ : Ambient d ↦ c (‖ξ‖ : ℂ)
  let C := ν.variation.real Set.univ
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  obtain ⟨hd,hb⟩ := angularFiniteMeasureTransform_entire_bounds ν hν
  obtain ⟨hEc,_hOc,hSlice⟩ :=
    radial_profiles_typeOne_slices_of_entire_bounds (d:=d) c hd C hC hb
  have hEq : E₀ = E := by
    funext ξ
    change (c (‖ξ‖ : ℂ)+c (- (‖ξ‖ : ℂ)))/2 = _
    rw [← Complex.ofReal_neg,show c ((-‖ξ‖ : ℝ) : ℂ) = c (‖ξ‖ : ℂ) from he ‖ξ‖]
    change (c (‖ξ‖ : ℂ) + c (‖ξ‖ : ℂ))/2 = c (‖ξ‖ : ℂ)
    ring
  have hE₀ : MemLp E₀ 2 volume := by rw [hEq]; exact h₂
  obtain ⟨u,huS,hu2,hui,huF,huN⟩ := angularFourier_unitBall_of_typeOne_slices E₀ hEc hE₀ C hC
    (fun θ hθ y hy ↦ (hSlice θ hθ y hy).1)
  rw [hEq] at huF huN
  exact ⟨u,huS,hu2,hui,huF,huN,fun R ↦ radial_angular_lift_rotation_ae
    u hu2 hui (fun t ↦ c (t : ℂ)) huF R⟩

/-- The actual odd transform has the continuous first-harmonic lift, with value
zero at the origin and no density assumption on the underlying line measure. -/
theorem finiteComplexMeasure_odd_angular_ball_lift {d : ℕ}
    (ν : MeasureTheory.VectorMeasure ℝ ℂ) [IsFiniteMeasure ν.variation]
    (hν : IsCarriedByUnitInterval ν)
    (ho : Function.Odd (fun t : ℝ ↦ angularFiniteMeasureTransform ν (t : ℂ)))
    (h₂ : MemLp (fun ξ : Ambient d ↦ angularFiniteMeasureTransform ν (‖ξ‖ : ℂ))
      2 volume) (i : Fin d) :
    let O := fun ξ : Ambient d ↦
      (ξ i : ℂ) * angularFiniteMeasureTransform ν (‖ξ‖ : ℂ) / (‖ξ‖ : ℂ)
    Continuous O ∧ O 0 = 0 ∧
      ∃ u : Ambient d → ℂ, tsupport u ⊆ Metric.closedBall 0 1 ∧ MemLp u 2 volume ∧
        Integrable u ∧ (∀ ξ, angularFourier u ξ = O ξ) ∧
        (∫ x : Ambient d, ‖u x‖^2) = ((2 * Real.pi)^d)⁻¹ * (∫ ξ : Ambient d, ‖O ξ‖^2) := by
  let c := angularFiniteMeasureTransform ν
  let o := fun z : ℂ ↦ (c z-c (-z))/2
  let O₀ (j : Fin d) (ξ : Ambient d) := (ξ j : ℂ)*o (‖ξ‖ : ℂ)/(‖ξ‖ : ℂ)
  let O (ξ : Ambient d) := (ξ i : ℂ)*c (‖ξ‖ : ℂ)/(‖ξ‖ : ℂ)
  let C := ν.variation.real Set.univ
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  obtain ⟨hd,hb⟩ := angularFiniteMeasureTransform_entire_bounds ν hν
  obtain ⟨_hEc,hOc,hSlice⟩ :=
    radial_profiles_typeOne_slices_of_entire_bounds (d:=d) c hd C hC hb
  have hoeq (t : ℝ) : o (t : ℂ) = c (t : ℂ) := by
    unfold o
    rw [← Complex.ofReal_neg,show c ((-t : ℝ) : ℂ) = -(c (t : ℂ)) from ho t]
    ring
  have hEq : O₀ i = O := by
    funext ξ
    unfold O₀ O
    rw [hoeq]
  have hOCont : Continuous O := by rw [← hEq]; exact hOc i
  have hO : MemLp O 2 volume := h₂.mono hOCont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by
      by_cases hz : ξ=0
      · simp [hz,O]
      · have hn : 0<‖ξ‖ := norm_pos_iff.mpr hz
        have hcoord : ‖(ξ i:ℂ)‖≤‖ξ‖ := by simpa using PiLp.norm_apply_le ξ i
        simp only [O,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
        rw [div_le_iff₀ hn]
        exact (mul_le_mul_of_nonneg_right (show |ξ i|≤‖ξ‖ by simpa using hcoord)
          (norm_nonneg _)).trans_eq (mul_comm _ _))
  refine ⟨hOCont,by simp,?_⟩
  apply angularFourier_unitBall_of_typeOne_slices O hOCont hO C hC
  intro θ hθ y hy
  rw [←hEq]
  exact (hSlice θ hθ y hy).2 i

end TuranConvex
