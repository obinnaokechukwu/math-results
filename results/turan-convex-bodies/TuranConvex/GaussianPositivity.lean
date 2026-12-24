module
public import TuranConvex.SpectralPositivity
public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Ring
public section
open Filter MeasureTheory
open scoped ComplexOrder FourierTransform RealInnerProductSpace Topology
open Real Complex Matrix
namespace TuranConvex

/-- Pointwise inversion by positive Gaussian regularization. Dual integrability is not assumed. -/
theorem tendsto_gaussian_fourierInv {d : ℕ} {f : Ambient d → ℂ} (hf : Integrable f)
    (v : Ambient d) (hv : ContinuousAt f v) :
    Tendsto (fun c : ℝ ↦ (𝓕⁻ (fun w : Ambient d ↦
      (Real.exp (-c⁻¹ * ‖w‖^2) : ℂ) * (𝓕 f) w)) v) atTop (𝓝 (f v)) := by
  let K (c : ℝ) (w : Ambient d) := cexp (-(c : ℂ)⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v,w⟫)
  have hker : Tendsto (fun c : ℝ ↦ ∫ w : Ambient d, (𝓕 (K c)) w • f w)
      atTop (𝓝 (f v)) := by
    apply (Real.tendsto_integral_gaussian_smul' hf hv).congr'
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc
    congr 1
    funext w
    simp only [K, fourier_gaussian_innerProductSpace' (by simpa using hc : 0 < ((c : ℂ)⁻¹).re)]
    congr 2
    · simp
    · congr 1
      simp
      ring
  apply hker.congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc
  have hK : Integrable (K c) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hc) _ _
  calc
    ∫ w : Ambient d, (𝓕 (K c)) w • f w
        = ∫ w : Ambient d, (K c w) • (𝓕 f) w := by
          simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Ambient d))
            Real.continuous_fourierChar continuous_inner hK hf
    _ = _ := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards with w
      simp only [K, smul_eq_mul, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      rw [real_inner_comm w v]
      ring

/-- Positive Fourier transform suffices, without an extra dual-integrability assumption. -/
theorem positiveDefinite_of_fourier_nonneg_L1 {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hpos : ∀ᵐ ξ, (0 : ℂ) ≤ (𝓕 f) ξ) :
    PositiveDefinite f := by
  classical
  let g (c : ℝ) (w : Ambient d) := (Real.exp (-c⁻¹ * ‖w‖^2) : ℂ) * (𝓕 f) w
  have hg (c : ℝ) (h : 0 < c) : Integrable (g c) := by
    have hk : Integrable (fun w : Ambient d ↦ (Real.exp (-c⁻¹ * ‖w‖^2) : ℂ)) := by
      simpa [Complex.ofReal_exp] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := ((c:ℂ)⁻¹)) (by simpa using h) 0 (0 : Ambient d)
    have hcf : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    simpa [g,mul_comm] using hk.bdd_mul (c := ∫ w, ‖f w‖) hcf.aestronglyMeasurable
      (Eventually.of_forall (Real.norm_fourier_le_integral_norm f))
  have hh (c : ℝ) (h : 0 < c) : PositiveDefinite (𝓕⁻ (g c)) := by
    apply positiveDefinite_fourierInv (hg c h)
    filter_upwards [hpos] with w hw
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩) hw
  intro n x
  apply Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro a
  let Q (u : Ambient d → ℂ) := star a ⬝ᵥ (Matrix.of (fun i j ↦ u (x i-x j)) *ᵥ a)
  have hQ : Tendsto (fun c : ℝ ↦ Q (𝓕⁻ (g c))) atTop (𝓝 (Q f)) := by
    simp only [Q, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    exact (tendsto_gaussian_fourierInv hf _ hc.continuousAt).mul_const _
  apply (isClosed_Ici : IsClosed (Set.Ici (0:ℂ))).mem_of_tendsto hQ
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc'
  exact Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mp (hh c hc' n x) a

/-- The sufficient direction in the paper's physical angular normalization. -/
theorem positiveDefinite_of_angularFourier_nonneg_L1 {d : ℕ} {f : Ambient d → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hpos : ∀ ξ, (0 : ℂ) ≤ angularFourier f ξ) :
    PositiveDefinite f := by
  apply positiveDefinite_of_fourier_nonneg_L1 hc hf
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simpa only [angularFourier_two_pi] using hpos ((2*Real.pi) • ξ)
end TuranConvex
