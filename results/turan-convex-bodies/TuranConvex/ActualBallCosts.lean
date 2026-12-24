module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.PolarBallMoments
import TuranConvex.AngularMomentDerivatives
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public section
open MeasureTheory Filter
namespace TuranConvex
private theorem generalL2_energy {d : ℕ} (u : Lp ℂ 2 (volume : Measure (Ambient d))) :
    ‖u‖^2 = ∫ x : Ambient d, ‖u x‖^2 := by
  have h := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
  have hh : (inner ℂ u u).re = ∫ x : Ambient d, ‖u x‖^2 := by
    rw [L2.inner_def]
    exact h.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]))
  simpa [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow] using hh

private theorem compact_closedBall_support {d : ℕ} (g : Ambient d → ℂ)
    (hs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1) : HasCompactSupport g :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) hs

private theorem mean_free_coord_trace {d : ℕ} (g : Ambient d → ℂ)
    (hgi : Integrable g) (hgs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1)
    (hsym : ∀ R : Ambient d ≃ₗᵢ[ℝ] Ambient d, (g ∘ R) =ᵐ[volume] g) (i : Fin d) :
    ((d:ℂ)*(∫ x : Ambient d, ((x i:ℂ)^2)*g x)) = ∫ x : Ambient d, ((‖x‖:ℂ)^2)*g x := by
  classical
  let S := Metric.closedBall (0 : Ambient d) 1
  let T := fun (j : Fin d) (x : Ambient d) ↦ (x j:ℂ)^2*g x
  have hg0 : ∀ x ∉ S, g x=0 := Function.support_subset_iff'.mp ((subset_tsupport g).trans hgs)
  have hi (j : Fin d) : Integrable (T j) := by
    have hc : Continuous (fun x : Ambient d ↦ (x j:ℂ)^2) :=
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).pow 2
    refine hgi.norm.mono' (hc.aestronglyMeasurable.mul hgi.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x∈S
    · have h1 : ‖x‖≤1 := by simpa [S] using hx
      have h2 : ‖(x j:ℂ)‖≤1 := (by simpa using PiLp.norm_apply_le x j : ‖(x j:ℂ)‖≤‖x‖).trans h1
      simp only [T,norm_mul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg (x j:ℂ)])
    · simp [T,hg0 x hx]
  have hcomp (j : Fin d) : (∫ x, T i x) = ∫ x, T j x := by
    let R : Ambient d ≃ₗᵢ[ℝ] Ambient d := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hr (x : Ambient d) : (R x) i=x j := by
      change x ((Equiv.swap i j).symm i) = x j
      simp
    rw [←R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (T i)]
    apply integral_congr_ae
    filter_upwards [hsym R] with x hx
    change g (R x)=g x at hx
    simp only [T,hr,hx]
  change ((d:ℂ)*(∫ x, T i x)) = _
  calc
    _ = ∑ _j : Fin d, ∫ x, T i x := by simp [nsmul_eq_mul]
    _ = ∑ j : Fin d, ∫ x, T j x := Finset.sum_congr rfl fun j _ ↦ hcomp j
    _ = ∫ x, ∑ j : Fin d, T j x := (integral_finsetSum _ (fun j _ ↦ hi j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [T,←Finset.sum_mul]
      congr 1
      exact_mod_cast (EuclideanSpace.real_norm_sq_eq x).symm

private theorem physical_ball_Cauchy {d : ℕ} (g : Ambient d → ℂ) (hg2 : MemLp g 2 volume)
    (hgs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1)
    (w : Ambient d → ℝ) (hw : Continuous w) :
    ‖∫ x : Ambient d, (w x:ℂ)*g x‖^2 ≤
      (∫ x in Metric.closedBall (0 : Ambient d) 1, (w x)^2) * (∫ x : Ambient d, ‖g x‖^2) := by
  let S := Metric.closedBall (0 : Ambient d) 1
  let a : Ambient d → ℂ := S.indicator (fun x ↦ (w x:ℂ))
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSm := hS.isClosed.measurableSet
  have hasq (x : Ambient d) : ‖a x‖^2=S.indicator (fun x ↦ (w x)^2) x := by
    by_cases hx : x∈S <;> simp [a,hx,sq_abs]
  have hae : AEStronglyMeasurable a volume :=
    ((Complex.continuous_ofReal.comp hw).aestronglyMeasurable.indicator hSm)
  have ha2 : MemLp a 2 volume := (memLp_two_iff_integrable_sq_norm hae).2 (by
    simp_rw [hasq]
    exact ((hw.pow 2).continuousOn.integrableOn_compact hS).integrable_indicator hSm)
  let l := ha2.toLp a
  let m := hg2.toLp g
  have hInto : inner ℂ l m = ∫ x : Ambient d, (w x:ℂ)*g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha2.coeFn_toLp,hg2.coeFn_toLp] with x ha hg
    change l x=a x at ha
    change m x=g x at hg
    rw [ha,hg]
    by_cases hx : x∈S
    · rw [RCLike.inner_apply']
      change (star (a x))*g x=_
      rw [show a x=(w x:ℂ) from Set.indicator_of_mem hx _]
      simp
    · have h0 : g x=0 := (Function.support_subset_iff'.mp ((subset_tsupport g).trans hgs)) x hx
      simp [h0]
  have hL : ‖l‖^2 = ∫ x in S, (w x)^2 := by
    rw [generalL2_energy,←integral_indicator hSm]
    apply integral_congr_ae
    filter_upwards [ha2.coeFn_toLp] with x hx
    change l x=a x at hx
    exact (congrArg (fun z : ℂ ↦ ‖z‖^2) hx).trans (hasq x)
  have hM : ‖m‖^2 = ∫ x : Ambient d, ‖g x‖^2 := by
    rw [generalL2_energy]
    apply integral_congr_ae
    filter_upwards [hg2.coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ ↦ ‖z‖^2) hx
  calc
    _ = ‖inner ℂ l m‖^2 := by rw [hInto]
    _ ≤ (‖l‖*‖m‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    _ = _ := by rw [mul_pow,hL,hM]

private theorem angular_coordinate_moments {d : ℕ} (g : Ambient d → ℂ)
    (hgi : Integrable g) (hgs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1) (i : Fin d) :
    let v := fun t : ℝ ↦ angularFourier g (t • EuclideanSpace.single i (1:ℝ))
    deriv v 0 = -Complex.I*(∫ x : Ambient d, (x i:ℂ)*g x) ∧
      deriv (deriv v) 0 = -(∫ x : Ambient d, (x i:ℂ)^2*g x) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let v := fun t : ℝ ↦ angularFourier g (t • e)
  have hb (x : Ambient d) : inner ℝ x e=x i := by
    simp [e,EuclideanSpace.inner_single_right]
  obtain ⟨D₁,D₂⟩ := angularFourier_directional_derivatives g hgi (compact_closedBall_support g hgs) e
  change deriv v 0 = _ ∧ deriv (deriv v) 0 = _
  have h1 := (D₁ 0).deriv
  have h2 := (D₂ 0).deriv
  constructor
  · rw [h1,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [hb,pow_one,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
    ring
  · rw [h2,←integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [hb,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,mul_pow,neg_sq,Complex.I_sq]
    ring

private theorem unitBall_from_probability {d : ℕ} (hd : 0<d) (w : Ambient d → ℝ) :
    (∫ x in polarUnitBall d, w x) = polarUnitBallVolume d*(∫ x : Ambient d, w x ∂unitBallHaarProb d) := by
  have hb := (probHaar_normalizations hd).1
  change (∫ x in polarUnitBall d, w x) = polarUnitBallVolume d*
    (∫ x : Ambient d, w x ∂(((volume : Measure (Ambient d)) (polarUnitBall d))⁻¹ • volume.restrict (polarUnitBall d)))
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (∫ x in polarUnitBall d, w x)=polarUnitBallVolume d*((polarUnitBallVolume d)⁻¹*(∫ x in polarUnitBall d, w x))
  rw [←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]

private theorem norm_sq_weight_integrable {d : ℕ} (g : Ambient d → ℂ) (hgi : Integrable g)
    (hs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1) :
    Integrable (fun x : Ambient d ↦ (‖x‖:ℂ)^2*g x) := by
  let S := Metric.closedBall (0 : Ambient d) 1
  have h0 : ∀ x ∉ S, g x=0 := Function.support_subset_iff'.mp ((subset_tsupport g).trans hs)
  refine hgi.norm.mono' (((Complex.continuous_ofReal.comp continuous_norm).pow 2).aestronglyMeasurable.mul
    hgi.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x∈S
  · have H : ‖x‖≤1 := by simpa [S] using hx
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg x])
  · simp [h0 x hx]

/-- The literal centered even second-moment cost in actual ball volume. The
physical inverse is normalized so that its angular transform is the profile. -/
theorem angular_ball_centered_second_cost {d : ℕ} (hd : 0<d) (g : Ambient d → ℂ)
    (hgi : Integrable g) (hg2 : MemLp g 2 volume)
    (hgs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1)
    (hsym : ∀ R : Ambient d ≃ₗᵢ[ℝ] Ambient d, (g ∘ R) =ᵐ[volume] g)
    (hcenter : (∫ x : Ambient d, g x)=0) (i : Fin d) :
    let e := EuclideanSpace.single i (1:ℝ)
    let v := fun t : ℝ ↦ angularFourier g (t • e)
    let b := (volume : Measure (Ambient d)).real (Metric.closedBall (0 : Ambient d) 1)
    ((d:ℝ)+2)^2 * ‖deriv (deriv v) 0‖^2 ≤
      (4/((d:ℝ)*((d:ℝ)+4))) * (b*(∫ x : Ambient d, ‖g x‖^2)) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let v := fun t : ℝ ↦ angularFourier g (t • e)
  let b := polarUnitBallVolume d
  let m := (d:ℝ)/((d:ℝ)+2)
  let w := fun x : Ambient d ↦ ‖x‖^2-m
  let J := ∫ x : Ambient d, (x i:ℂ)^2*g x
  let S := polarUnitBall d
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have h2 : ((d:ℝ)+2)≠0 := by positivity
  have h4 : ((d:ℝ)+4)≠0 := by positivity
  have hpos : 0<(d:ℝ)^2 := sq_pos_of_pos hd'
  have hw : Continuous w := (continuous_norm.pow 2).sub continuous_const
  have hc := physical_ball_Cauchy g hg2 hgs w hw
  have hInt (x : Ambient d) : (w x:ℂ)*g x = (‖x‖:ℂ)^2*g x-(m:ℂ)*g x := by
    unfold w;push_cast;ring
  have Htrace := mean_free_coord_trace g hgi hgs hsym i
  have hJ : (∫ x : Ambient d, (w x:ℂ)*g x)=(d:ℂ)*J := by
    simp_rw [hInt]
    rw [integral_sub (norm_sq_weight_integrable g hgi hgs) (hgi.const_mul _),integral_const_mul,hcenter,mul_zero,sub_zero]
    exact Htrace.symm
  have hW : (∫ x in S, (w x)^2) = b*(4*(d:ℝ)/(((d:ℝ)+4)*((d:ℝ)+2)^2)) := by
    rw [unitBall_from_probability hd]
    exact congrArg (fun t : ℝ ↦ b*t) (integral_centered_norm_sq_unitBallProb hd)
  have hv : deriv (deriv v) 0 = -J := (angular_coordinate_moments g hgi hgs i).2
  change ‖∫ x : Ambient d, (w x:ℂ)*g x‖^2 ≤
    (∫ x in S, (w x)^2)*(∫ x : Ambient d, ‖g x‖^2) at hc
  rw [hJ,hW] at hc
  have hm : (d:ℝ)^2*‖J‖^2 ≤ b*(4*(d:ℝ)/(((d:ℝ)+4)*((d:ℝ)+2)^2))*(∫ x : Ambient d, ‖g x‖^2) := by
    simpa [norm_mul,mul_pow,abs_of_nonneg hd'.le] using hc
  change ((d:ℝ)+2)^2*‖deriv (deriv v) 0‖^2 ≤ 4/((d:ℝ)*((d:ℝ)+4))*(b*(∫ x : Ambient d, ‖g x‖^2))
  rw [hv,norm_neg]
  calc
    _ = (((d:ℝ)+2)^2/((d:ℝ)^2))*((d:ℝ)^2*‖J‖^2) := by field_simp
    _ ≤ (((d:ℝ)+2)^2/((d:ℝ)^2))*(b*(4*(d:ℝ)/(((d:ℝ)+4)*((d:ℝ)+2)^2))*(∫ x : Ambient d, ‖g x‖^2)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp

/-- The actual ball first-coordinate moment bound used for the odd lift. -/
theorem angular_ball_first_cost {d : ℕ} (hd : 0<d) (g : Ambient d → ℂ)
    (hgi : Integrable g) (hg2 : MemLp g 2 volume)
    (hgs : tsupport g ⊆ Metric.closedBall (0 : Ambient d) 1) (i : Fin d) :
    let e := EuclideanSpace.single i (1:ℝ)
    let v := fun t : ℝ ↦ angularFourier g (t • e)
    let b := (volume : Measure (Ambient d)).real (Metric.closedBall (0 : Ambient d) 1)
    ‖deriv v 0‖^2 ≤ (b / ((d:ℝ)+2)) * (∫ x : Ambient d, ‖g x‖^2) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let v := fun t : ℝ ↦ angularFourier g (t • e)
  let b := polarUnitBallVolume d
  let w := fun x : Ambient d ↦ x i
  have hw : Continuous w := PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have hc := physical_ball_Cauchy g hg2 hgs w hw
  have hW : (∫ x in polarUnitBall d, (w x)^2) = b/((d:ℝ)+2) := by
    rw [unitBall_from_probability hd]
    change b*(∫ x : Ambient d, (x i)^2 ∂unitBallHaarProb d)=_
    rw [integral_coordinate_sq_unitBallProb hd i];ring
  have hv : deriv v 0 = -Complex.I*(∫ x : Ambient d, (w x:ℂ)*g x) := (angular_coordinate_moments g hgi hgs i).1
  change ‖∫ x : Ambient d, (w x:ℂ)*g x‖^2 ≤
    (∫ x in polarUnitBall d, (w x)^2)*(∫ x : Ambient d, ‖g x‖^2) at hc
  rw [hW] at hc
  change ‖deriv v 0‖^2 ≤ b/((d:ℝ)+2)*(∫ x : Ambient d, ‖g x‖^2)
  rw [hv]
  simpa [norm_mul] using hc
end TuranConvex
