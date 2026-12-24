module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialFourierBoundarySmoothRows
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryCapDecay
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryCentralDecay
import TuranConvex.ManuscriptActualCompactParameterIntegralIteratedDeriv
import TuranConvex.ManuscriptIteratedRealParamPartialJoint
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open Set Filter Metric MeasureTheory
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- Claim 1, high frequencies, for the actual original finite
polynomial support path. The exact two caps and central latitude
pay the same physical decay before the true i/t factor. This is a
bound for the derivative of the original normalized profile, not
for a different supplied oscillatory model. -/
public theorem manuscript_actual_finite_polynomial_fourier_high_frequency
    (d m : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ δ>0, ∀ j : ℕ, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S, ∀ t : ℝ, 1≤|t| →
      ‖iteratedDeriv j (fun u => ψ u t θ) s‖≤C/(|t| * (Real.sqrt |t|)^d) := by
  intro E S μ h K ψ
  obtain ⟨q,a,hSm,b,hb,hRow⟩ := manuscript_actual_finite_polynomial_fourier_boundary_smooth_rows d m P he
  have hQ (s : ℝ) (hs : |s|<b) (θ w : E) (hθ : ‖θ‖=1) :=
    (hRow s hs ⟨θ,mem_sphere_zero_iff_norm.mpr hθ⟩).1 w
  obtain ⟨aPlus,hPlusPos,hPlus⟩ := manuscript_actual_finite_polynomial_boundary_cap_decay d m hd P he
    1 (abs_one) q a hSm b hb hQ
  obtain ⟨aMinus,hMinusPos,hMinus⟩ := manuscript_actual_finite_polynomial_boundary_cap_decay d m hd P he
    (-1) (by rw [abs_neg,abs_one]) q a hSm b hb hQ
  obtain ⟨c,hc,hCenter⟩ := manuscript_actual_finite_polynomial_boundary_central_decay d m hd P he
    q a hSm b hb hQ
  let δ := min b (min aPlus (min aMinus c))
  refine ⟨δ,lt_min hb (lt_min hPlusPos (lt_min hMinusPos hc)),?_⟩
  intro j
  obtain ⟨Bplus,hBplus,hUp⟩ := hPlus j
  obtain ⟨Bminus,hBminus,hUn⟩ := hMinus j
  obtain ⟨B₀,hB₀,hUc⟩ := hCenter j
  let B := Bplus+Bminus+B₀
  refine ⟨B,add_nonneg (add_nonneg hBplus hBminus) hB₀,?_⟩
  intro s hs θ t ht
  have ht0 : 0 < |t| := zero_lt_one.trans_le ht
  have ht₀ := abs_pos.mp ht0
  have hsb := hs.trans_le (min_le_left b (min aPlus (min aMinus c)))
  have hs₁ := hs.trans_le (min_le_right b (min aPlus (min aMinus c)))
  have hsp := hs₁.trans_le (min_le_left aPlus (min aMinus c))
  have hs₂ := hs₁.trans_le (min_le_right aPlus (min aMinus c))
  have hsn := hs₂.trans_le (min_le_left aMinus c)
  have hsc := hs₂.trans_le (min_le_right aMinus c)
  let z := Complex.I*Complex.ofReal (-t)
  let f := fun u : ℝ × E × E =>
    Complex.exp (z*Complex.ofReal (q u))*Complex.ofReal (a u)
  let G := fun w : S => (θ.val,w.val)
  let σ := μ.toSphere
  let T := fun s : ℝ => ∫ w : S, f (s,G w) ∂σ
  let F := fun w : S => iteratedDeriv j (fun u : ℝ => f (u,G w)) s
  have hf (n : ℕ) : ContDiff ℝ n f :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hSm n).1)).cexp).mul
      (Complex.ofRealCLM.contDiff.comp (hSm n).2)
  let U := ({θ.val} : Set E) ×ˢ S
  have hU : IsCompact U := isCompact_singleton.prod (isCompact_sphere _ _)
  have hG : Continuous G := continuous_const.prodMk continuous_subtypeVal
  have hGA : ∀ᵐ w ∂σ, G w∈U :=
    Filter.Eventually.of_forall (fun w => ⟨mem_singleton _,w.property⟩)
  have hTD := manuscript_actual_compact_parameter_integral_iterated_deriv σ G hG U hU hGA f hf j
  let k := Complex.I/Complex.ofReal t
  have hN : ∀ᶠ u in 𝓝 s, |u|<b :=
    (continuous_abs.continuousAt.tendsto).eventually (Iio_mem_nhds hsb)
  have hT : (fun u => ψ u t θ) =ᶠ[𝓝 s] (fun u => k*T u) := by
    filter_upwards [hN] with u hu
    have hh := (hRow u hu θ).2.2 t ht₀
    change ψ u t θ=k*(∫ w : S,
      Complex.exp (Complex.I*Complex.ofReal (-(t*q (u,θ.val,w.val))))*
        Complex.ofReal (a (u,θ.val,w.val)) ∂σ) at hh
    rw [hh]
    apply congrArg (fun y : ℂ => k*y)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    change Complex.exp (Complex.I*Complex.ofReal (-(t*q (u,θ.val,w.val))))*
      Complex.ofReal (a (u,θ.val,w.val))=
      Complex.exp (z*Complex.ofReal (q (u,θ.val,w.val)))*Complex.ofReal (a (u,θ.val,w.val))
    rw [show -(t*q (u,θ.val,w.val))=(-t)*q (u,θ.val,w.val) from (neg_mul _ _).symm,
      Complex.ofReal_mul,← mul_assoc]
  have hJet : iteratedDeriv j (fun u => ψ u t θ) s=k*(∫ w : S, F w ∂σ) := by
    rw [(hT.iteratedDeriv j).self_of_nhds,iteratedDeriv_const_mul_field,hTD.1 s]
  let y := fun w : S => inner ℝ θ.val w.val
  let Fplus := fun w : S => manuscriptLatitudeCapMask (y w) • F w
  let Fminus := fun w : S => manuscriptLatitudeCapMask (-y w) • F w
  let F₀ := fun w : S => manuscriptLatitudeCentralMask (y w) • F w
  have hF := hTD.2.2 s
  have hY : Continuous y := continuous_const.inner continuous_subtypeVal
  have hMasks := manuscript_latitude_physical_masks_data
  have hMaskCap : Continuous manuscriptLatitudeCapMask := (hMasks.2.2.2.1 0).1.continuous
  have hIplus : Integrable Fplus σ := hF.bdd_smul 1
    (hMaskCap.comp hY).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => by
      rw [Real.norm_eq_abs]
      change |manuscriptLatitudeCapMask (y w)|≤1
      rw [abs_of_nonneg (hMasks.2.2.1 (y w)).1]
      exact (hMasks.2.2.1 (y w)).2))
  have hIminus : Integrable Fminus σ := hF.bdd_smul 1
    (hMaskCap.comp hY.neg).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => by
      rw [Real.norm_eq_abs]
      change |manuscriptLatitudeCapMask (-y w)|≤1
      rw [abs_of_nonneg (hMasks.2.2.1 (-y w)).1]
      exact (hMasks.2.2.1 (-y w)).2))
  have hI₀ : Integrable F₀ σ := by
    have hEq : F₀=(fun w : S => F w-(Fplus w+Fminus w)) := by
      funext w
      change (1-manuscriptLatitudeCapMask (y w)-manuscriptLatitudeCapMask (-y w)) •
        F w=F w-(_+_)
      simp only [sub_smul,one_smul,Fplus,Fminus,sub_sub,add_smul]
    rw [hEq]
    exact hF.sub (hIplus.add hIminus)
  have hSplit : (∫ w : S, F w ∂σ) =
      (∫ w : S, Fplus w ∂σ)+(∫ w : S, Fminus w ∂σ)+(∫ w : S, F₀ w ∂σ) := by
    calc
      (∫ w : S, F w ∂σ) = ∫ w : S, (Fplus w+Fminus w)+F₀ w ∂σ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro w
        simp only [Fplus,Fminus,F₀,manuscriptLatitudeCentralMask,← add_smul]
        rw [show manuscriptLatitudeCapMask (y w)+manuscriptLatitudeCapMask (-y w)+
          (1-manuscriptLatitudeCapMask (y w)-manuscriptLatitudeCapMask (-y w))=1 by ring,one_smul]
      _ = (∫ w : S, Fplus w+Fminus w ∂σ)+(∫ w : S, F₀ w ∂σ) :=
        integral_add (hIplus.add hIminus) hI₀
      _ = _ := congrArg (fun c : ℂ => c+(∫ w : S, F₀ w ∂σ))
        (integral_add hIplus hIminus)
  let S₀ := (Real.sqrt |t|)^d
  have hSS : 0<S₀ := pow_pos (Real.sqrt_pos.mpr ht0) _
  have hP : S₀*‖∫ w : S, Fplus w ∂σ‖≤Bplus := by
    simpa only [S₀,Fplus,F,y,f,G,σ,μ,one_smul] using hUp s hsp θ t ht₀
  have hM : S₀*‖∫ w : S, Fminus w ∂σ‖≤Bminus := by
    simpa only [S₀,Fminus,F,y,f,G,σ,μ,neg_one_smul,inner_neg_left] using hUn s hsn θ t ht₀
  have hC : S₀*‖∫ w : S, F₀ w ∂σ‖≤B₀ := by
    simpa only [S₀,F₀,F,y,f,G,σ,μ] using hUc s hsc θ t ht
  have hBig : S₀*‖∫ w : S, F w ∂σ‖≤B := by
    rw [hSplit]
    have h₂ := norm_add_le ((∫ w : S, Fplus w ∂σ)+(∫ w : S, Fminus w ∂σ)) (∫ w : S, F₀ w ∂σ)
    have h₁ := norm_add_le (∫ w : S, Fplus w ∂σ) (∫ w : S, Fminus w ∂σ)
    have h₃ := add_le_add h₁ (le_refl ‖∫ w : S, F₀ w ∂σ‖)
    exact (mul_le_mul_of_nonneg_left (h₂.trans h₃) hSS.le).trans (by
      rw [mul_add,mul_add]
      exact add_le_add (add_le_add hP hM) hC)
  have hBound : ‖∫ w : S, F w ∂σ‖≤B/S₀ := (le_div_iff₀ hSS).mpr
    (by rw [mul_comm]; exact hBig)
  rw [hJet,norm_mul,show ‖k‖=|t|⁻¹ by simp only [k,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,one_div]]
  calc
    _ ≤ |t|⁻¹*(B/S₀) := mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by simp only [S₀,div_eq_mul_inv,mul_inv_rev]; ring

end TuranConvex
