module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.GaussianContour
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public section
open MeasureTheory Filter
open scoped Topology
namespace TuranConvex

private noncomputable def gw {E : Type*} [Norm E] (T : ℝ) (y : E) : ℝ :=
  (1+‖y‖)*Real.exp (-(T^2)⁻¹*‖y‖^2)

section Gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gw_pos (T : ℝ) (y : E) : 0 ≤ gw T y := by dsimp [gw]; positivity

private theorem ig1 : Integrable (gw 1 : E → ℝ) := by
  have H := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=E) (b:=((1/2:ℝ):ℂ)) (by norm_num) 0 0).norm
  have hi : Integrable (fun y : E ↦ Real.exp (-(1/2:ℝ)*‖y‖^2)) := by
    simpa [Complex.norm_exp,Complex.mul_re,pow_two] using H
  apply (hi.const_mul 2).mono'
  · apply Continuous.aestronglyMeasurable; unfold gw;fun_prop
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (gw_pos 1 y)]
    simp only [gw,one_pow,inv_one,neg_one_mul]
    have h := Real.add_one_le_exp (‖y‖^2/2)
    have hl : 1+‖y‖ ≤ 2*Real.exp (‖y‖^2/2) := by nlinarith [sq_nonneg (‖y‖-1)]
    apply (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans
    rw [mul_assoc,←Real.exp_add]
    apply le_of_eq;congr 2;ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gw_scaled {T : ℝ} (hT : 1≤T) (y : E) : gw T y ≤ T*gw 1 (T⁻¹ • y) := by
  have hP : 0<T := by linarith
  simp only [gw,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hP),one_pow,inv_one,neg_one_mul]
  have H : -(T^2)⁻¹*‖y‖^2 = -(T⁻¹*‖y‖)^2 := by ring
  rw [H,←mul_assoc];gcongr
  field_simp;linarith

private theorem gw_int {T : ℝ} (hT : 1≤T) : Integrable (gw T : E → ℝ) := by
  have hP : 0<T := by linarith
  apply ((ig1 (E:=E)).comp_smul (inv_ne_zero hP.ne')).const_mul T |>.mono'
  · apply Continuous.aestronglyMeasurable;unfold gw;fun_prop
  · filter_upwards with y;simpa [Real.norm_eq_abs,abs_of_nonneg (gw_pos T y)] using gw_scaled hT y

private theorem gw_mass {T : ℝ} (hT : 1≤T) : (∫ y : E, gw T y) ≤
    T^(Module.finrank ℝ E+1)*(∫ y : E, gw 1 y) := by
  have hP : 0<T := by linarith
  calc
    _ ≤ ∫ y : E, T*gw 1 (T⁻¹ • y) := integral_mono_of_nonneg
      (Eventually.of_forall (gw_pos T)) (((ig1 (E:=E)).comp_smul (inv_ne_zero hP.ne')).const_mul T)
      (Eventually.of_forall (gw_scaled hT))
    _ = _ := by rw [integral_const_mul,Measure.integral_comp_inv_smul,abs_of_pos (pow_pos hP _),smul_eq_mul,pow_succ];ring
end Gauss

private theorem poly_prod (r y T : ℝ) (hr : 0≤r) (hy : 0≤y) (hT : 0≤T) :
    1+y+r+T ≤ (1+T)*(1+y)*(1+r) := by
  nlinarith [mul_nonneg hr hy,mul_nonneg hr hT,mul_nonneg hy hT,mul_nonneg (mul_nonneg hr hy) hT]

private noncomputable def lineK (G : ℝ → ℂ) (ε s r : ℝ) :=
  G r*Complex.exp (-(ε:ℂ)*(r:ℂ)^2+Complex.I*s*r)

private theorem lineK_norm (G : ℝ → ℂ) (ε s r : ℝ) :
    ‖lineK G ε s r‖=‖G r‖*Real.exp (-ε*r^2) := by
  simp [lineK,Complex.norm_exp,pow_two,Complex.mul_re,Complex.mul_im]

private theorem line_bound (F : ℝ → ℂ) (C y : ℝ) (hC : 0≤C) (hy : 0≤y)
    (H : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ,G r=F r) ∧
      ∀ z : ℂ, ‖G z‖ ≤ C*(1+y+‖z‖)*Real.exp |z.im|)
    (s T : ℝ) (hT : 1≤T) :
    ‖∫ r : ℝ,lineK F (T^2)⁻¹ s r‖ ≤
      Real.exp (1-(s-1)*T)*(C*(1+T)*(1+y))*(∫ r : ℝ, gw T r) := by
  obtain ⟨G,hG,he,hb⟩ := H
  have hP : 0<T := by linarith
  have hh := gaussian_contour_decay G hG (C*(1+y)) C (by positivity) hC
    (by intro z;convert hb z using 1;ring) (T^2)⁻¹ s T (by positivity) hP.le
  have hform : (T^2)⁻¹*T^2=1 := inv_mul_cancel₀ (pow_ne_zero _ hP.ne')
  simp_rw [he,hform] at hh
  apply hh.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg
  · filter_upwards with r;positivity
  · exact (gw_int hT).const_mul _
  · filter_upwards with r
    simp only [gw,Real.norm_eq_abs,sq_abs,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc
      _ = C*(1+y+|r|+T) := by ring
      _ ≤ C*((1+T)*(1+y)*(1+|r|)) := mul_le_mul_of_nonneg_left (poly_prod |r| y T (abs_nonneg _) hy hP.le) hC
      _ = _ := by ring

private noncomputable def J {W : Type*} [Norm W] (P : ℝ × W → ℂ) (T s : ℝ) (z : ℝ × W) : ℂ :=
  (Real.exp (-(T^2)⁻¹*‖z.2‖^2):ℂ)*lineK (fun r ↦ P (r,z.2)) (T^2)⁻¹ s z.1

private theorem product_kernel_bound {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (P : ℝ × W → ℂ) (hP : Continuous P) (C : ℝ) (hC : 0≤C)
    (H : ∀ y : W, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ,G r=P (r,y)) ∧
      ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) (T s : ℝ) (hT : 1≤T) :
    ‖∫ z : ℝ × W, J P T s z‖ ≤ Real.exp (1-(s-1)*T)*(C*(1+T))*
      ((∫ r : ℝ,gw T r)*(∫ y : W, gw T y)) := by
  have hs (r : ℝ) (y : W) : ‖P (r,y)‖≤ C*((1+|r|)*(1+‖y‖)) := by
    obtain ⟨G,_,hg,hb⟩ := H y
    have h := hb r
    simp [hg,Real.norm_eq_abs] at h
    apply h.trans;gcongr
    nlinarith [mul_nonneg (norm_nonneg y) (abs_nonneg r)]
  have hi : Integrable (J P T s) (volume.prod volume) := by
    apply (((gw_int (E:=ℝ) hT).mul_prod (gw_int (E:=W) hT)).const_mul C).mono'
    · apply Continuous.aestronglyMeasurable
      unfold J lineK;fun_prop
    · filter_upwards with z
      obtain ⟨r,y⟩ := z
      simp only [J,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),lineK_norm]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hs r y)
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans
      apply le_of_eq
      simp only [gw,Real.norm_eq_abs,sq_abs];ring
  have hi' : Integrable (Function.uncurry (fun r y ↦ J P T s (r,y))) (volume.prod volume) := hi
  change ‖∫ z : ℝ × W, J P T s z ∂(volume.prod volume)‖ ≤ _
  rw [integral_prod _ hi,integral_integral_swap hi']
  let M := Real.exp (1-(s-1)*T)*(C*(1+T))*(∫ r : ℝ, gw T r)
  calc
    _ ≤ ∫ y : W, ‖∫ r : ℝ, J P T s (r,y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : W, M*gw T y := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) ((gw_int hT).const_mul M)
      filter_upwards with y
      simp only [J]
      rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      apply (mul_le_mul_of_nonneg_left (line_bound _ C ‖y‖ hC (norm_nonneg y) (H y) s T hT)
         (Real.exp_pos _).le).trans
      apply le_of_eq;dsimp [M,gw];ring
    _ = _ := by rw [integral_const_mul]; dsimp [M];ring

private theorem product_limit {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (P : ℝ × W → ℂ) (hP : Continuous P) (C : ℝ) (hC : 0≤C)
    (H : ∀ y : W, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ,G r=P (r,y)) ∧
      ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) (s : ℝ) (hs : 1<s) :
    Tendsto (fun n : ℕ ↦ ∫ z : ℝ × W, J P (n+1) s z) atTop (𝓝 0) := by
  let m := Module.finrank ℝ W
  let L := ∫ r : ℝ, gw 1 r
  let V := ∫ y : W, gw 1 y
  let D := Real.exp 1*(2*C)*L*V
  have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m+4:ℕ):ℝ) (s-1) (sub_pos.mpr hs)
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ ↦ D*(((n:ℝ)+1)^(m+4)*Real.exp (-(s-1)*((n:ℝ)+1)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_zero] using (hpow.comp ht).const_mul D
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hd
  filter_upwards with n
  let T : ℝ := n+1
  have hT : 1≤T := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hP' : 0<T := by linarith
  have hL : 0≤L := integral_nonneg (gw_pos 1)
  have hV : 0≤V := integral_nonneg (gw_pos 1)
  have hM₁ : (∫ r : ℝ, gw T r) ≤ T^2*L := by simpa [L] using (gw_mass (E:=ℝ) hT)
  have hM₂ : (∫ y : W, gw T y) ≤ T^(m+1)*V := gw_mass hT
  apply (product_kernel_bound P hP C hC H T s hT).trans
  calc
    _ ≤ Real.exp (1-(s-1)*T)*(C*(2*T))*(T^2*L*(T^(m+1)*V)) := by
      have hpref : Real.exp (1-(s-1)*T)*(C*(1+T)) ≤ Real.exp (1-(s-1)*T)*(C*(2*T)) := by gcongr; linarith
      exact mul_le_mul hpref (mul_le_mul hM₁ hM₂ (integral_nonneg (gw_pos _)) (by positivity)) (mul_nonneg (integral_nonneg (gw_pos T)) (integral_nonneg (gw_pos T))) (by positivity)
    _ = D*(T^(m+4)*Real.exp (-(s-1)*T)) := by
      rw [sub_eq_add_neg,Real.exp_add]
      simp only [Nat.add_comm m 4,pow_add,pow_succ,neg_mul]
      dsimp [D];ring

/-- An actual Gaussian-smoothed angular inverse vanishes in the limit outside the unit ball
under the type-one growth condition on the genuine transverse extensions. -/
theorem gaussian_angular_inverse_tendsto_zero_outside {d : ℕ} (F : Ambient d → ℂ)
    (hF : Continuous F) (C : ℝ) (hC : 0 ≤ C)
    (hslice : ∀ θ : Ambient d, ‖θ‖=1 → ∀ y : Ambient d, inner ℝ θ y=0 →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=F (r • θ+y)) ∧
        ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) :
    ∀ x : Ambient d, 1<‖x‖ →
      Tendsto (fun n : ℕ ↦ ∫ ξ : Ambient d, F ξ*Complex.exp
        (-((n+1:ℝ)^2:ℂ)⁻¹*(‖ξ‖^2:ℝ)+Complex.I*(inner ℝ ξ x:ℂ))) atTop (𝓝 0) := by
  intro x hx
  have hpos : 0<‖x‖ := by linarith
  let θ := ‖x‖⁻¹ • x
  have hθ : ‖θ‖=1 := by simp [θ,norm_smul,hpos.ne']
  have hxθ : x=‖x‖ • θ := by simp [θ,smul_smul,hpos.ne']
  let a := LinearIsometry.toSpanSingleton ℝ (Ambient d) hθ
  let V := LinearMap.range a.toLinearMap
  let e : ℝ ≃ₗᵢ[ℝ] ↥V := a.equivRange
  let q : (ℝ × ↥Vᗮ) ≃ₜ Ambient d := (e.toHomeomorph.prodCongr (Homeomorph.refl _)).trans
    ((WithLp.homeomorphProd 2 V Vᗮ).symm.trans V.orthogonalDecomposition.symm.toHomeomorph)
  have hq (p : ℝ × ↥Vᗮ) : q p = p.1 • θ + (p.2:Ambient d) := by
    apply Submodule.orthogonalDecomposition_symm_apply
  have hmp : MeasurePreserving q := V.orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp V Vᗮ).comp (e.measurePreserving.prod (MeasurePreserving.id _)))
  have hV : θ ∈ V := ⟨1,by change (1:ℝ) • θ=θ;simp⟩
  have hy (y : ↥Vᗮ) : inner ℝ θ (y:Ambient d)=0 := (V.mem_orthogonal _).mp y.property θ hV
  have hqnorm (r : ℝ) (y : ↥Vᗮ) : ‖q (r,y)‖^2=r^2+‖y‖^2 := by
    rw [hq,norm_add_sq_real,inner_smul_left,norm_smul,hy,hθ];simp [Real.norm_eq_abs,sq_abs]
  have hqx (r : ℝ) (y : ↥Vᗮ) : inner ℝ (q (r,y)) x = ‖x‖*r := by
    conv_lhs => rhs;rw [hxθ]
    rw [inner_smul_right,real_inner_comm,hq,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,hy,hθ];simp
  have H : ∀ y : ↥Vᗮ, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=(F ∘ q) (r,y)) ∧
      ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im| := by
    intro y;obtain ⟨G,hg,he,hb⟩ := hslice θ hθ y (hy y)
    exact ⟨G,hg,fun r ↦ by simpa [Function.comp_apply,hq] using he r,hb⟩
  apply (product_limit (F ∘ q) (hF.comp q.continuous) C hC H ‖x‖ hx).congr'
  filter_upwards with n
  rw [←hmp.integral_comp q.toMeasurableEquiv.measurableEmbedding (fun ξ : Ambient d ↦
    F ξ*Complex.exp (-((n+1:ℝ)^2:ℂ)⁻¹*(‖ξ‖^2:ℝ)+Complex.I*(inner ℝ ξ x:ℂ)))]
  apply integral_congr_ae; filter_upwards with p
  obtain ⟨r,y⟩ := p
  simp only [J,lineK,Function.comp_apply,hqnorm,hqx]
  push_cast
  rw [mul_left_comm,←Complex.exp_add]
  congr 2;ring
end TuranConvex
