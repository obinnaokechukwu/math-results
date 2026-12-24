module
public import TuranConvex.Interface
public import Mathlib.Analysis.Fourier.LpSpace
import all TuranConvex.Interface
import TuranConvex.SpectralPositivity
import TuranConvex.AngularBallSupport
import TuranConvex.RadialSlices
import TuranConvex.PlancherelCompatibility
public section
open MeasureTheory Filter
open scoped FourierTransform
namespace TuranConvex
private theorem lift_even_rotation_ae {d : ℕ} (u : Ambient d → ℂ) (hu2 : MemLp u 2 volume)
    (hui : Integrable u) (e : ℝ → ℂ)
    (he : ∀ ξ : Ambient d, angularFourier u ξ = e ‖ξ‖) (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) :
    (u ∘ R) =ᵐ[volume] u := by
  let v := u ∘ R
  have hv2 : MemLp v 2 volume := hu2.comp_measurePreserving R.measurePreserving
  have hvi : Integrable v := (R.measurePreserving.integrable_comp hui.aestronglyMeasurable).mpr hui
  have hs : (𝓕 v : Ambient d → ℂ) = 𝓕 u := by
    ext w
    rw [show v=u ∘ R from rfl,Real.fourier_comp_linearIsometry]
    rw [←angularFourier_two_pi,←angularFourier_two_pi,he,he]
    rw [←R.map_smul,R.norm_map]
  have h1 := (fourier_integrals_eq_L2_ae v hvi hv2).1
  have h2 := (fourier_integrals_eq_L2_ae u hui hu2).1
  have hEq : (𝓕 (hv2.toLp v) : Lp ℂ 2 volume) = 𝓕 (hu2.toLp u) :=
    Lp.ext (h1.symm.trans ((Filter.EventuallyEq.of_eq hs).trans h2))
  have hvu : hv2.toLp v = hu2.toLp u :=
    (Lp.fourierTransformₗᵢ (Ambient d) ℂ).injective hEq
  exact hv2.coeFn_toLp.symm.trans (hvu ▸ hu2.coeFn_toLp)

/-- The actual compact line factor yields even radial and odd first-harmonic
angular inverse densities supported in the closed Euclidean unit ball. -/
theorem actual_even_odd_ball_lifts {d : ℕ} (g : ℝ → ℂ) (hgi : Integrable g)
    (hg : tsupport g ⊆ Set.Icc (-1:ℝ) 1)
    (hc : Differentiable ℂ (fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t))) :
    let c := fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t)
    let ce := fun z : ℂ ↦ (c z+c (-z))/2
    let co := fun z : ℂ ↦ (c z-c (-z))/2
    let E := fun ξ : Ambient d ↦ ce (‖ξ‖:ℂ)
    let O := fun ξ : Ambient d ↦ co (‖ξ‖:ℂ)
    let F := fun (i : Fin d) (ξ : Ambient d) ↦ (ξ i:ℂ)*O ξ/(‖ξ‖:ℂ)
    let IsLift := fun (P u : Ambient d → ℂ) ↦
      tsupport u ⊆ Metric.closedBall 0 1 ∧ MemLp u 2 volume ∧ Integrable u ∧
        (∀ ξ, angularFourier u ξ=P ξ) ∧
        (∫ x : Ambient d, ‖u x‖^2) = (((2*Real.pi)^d)⁻¹) * (∫ ξ : Ambient d, ‖P ξ‖^2)
    MemLp E 2 volume → MemLp O 2 volume →
      (∃ u, IsLift E u ∧ ∀ R : Ambient d ≃ₗᵢ[ℝ] Ambient d, (u ∘ R) =ᵐ[volume] u) ∧
      ∀ i : Fin d, ∃ u, IsLift (F i) u := by
  let c := fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t)
  let ce := fun z : ℂ ↦ (c z+c (-z))/2
  let co := fun z : ℂ ↦ (c z-c (-z))/2
  let E := fun ξ : Ambient d ↦ ce (‖ξ‖:ℂ)
  let O := fun ξ : Ambient d ↦ co (‖ξ‖:ℂ)
  let F := fun (i : Fin d) (ξ : Ambient d) ↦ (ξ i:ℂ)*O ξ/(‖ξ‖:ℂ)
  let C := ∫ t : ℝ, ‖g t‖
  have hC : 0≤C := integral_nonneg fun _ ↦ norm_nonneg _
  let Lift := fun P u : Ambient d → ℂ ↦
    tsupport u ⊆ Metric.closedBall 0 1 ∧ MemLp u 2 volume ∧ Integrable u ∧
      (∀ ξ, angularFourier u ξ=P ξ) ∧
      (∫ x : Ambient d, ‖u x‖^2) = (((2*Real.pi)^d)⁻¹) * (∫ ξ : Ambient d, ‖P ξ‖^2)
  change MemLp E 2 volume → MemLp O 2 volume →
    (∃ u, Lift E u ∧ ∀ R : Ambient d ≃ₗᵢ[ℝ] Ambient d, (u ∘ R) =ᵐ[volume] u) ∧
    ∀ i : Fin d, ∃ u, Lift (F i) u
  intro hE hO
  obtain ⟨hEc,hFc,hslice⟩ := actual_radial_profiles_typeOne_slices (d:=d) g hgi hg hc
  have hF (i : Fin d) : MemLp (F i) 2 volume := hO.mono ((hFc i).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ by
      by_cases hz : ξ=0
      · simp [hz,F]
      · have hn : 0<‖ξ‖ := norm_pos_iff.mpr hz
        have hcoord : ‖(ξ i:ℂ)‖≤‖ξ‖ := by simpa using PiLp.norm_apply_le ξ i
        simp only [F,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
        rw [div_le_iff₀ hn]
        exact (mul_le_mul_of_nonneg_right (show |ξ i|≤‖ξ‖ by simpa using hcoord) (norm_nonneg _)).trans_eq (mul_comm _ _))
  constructor
  · obtain ⟨u,huS,hu2,hui,huF,huN⟩ := angularFourier_unitBall_of_typeOne_slices E hEc hE C hC
      (fun θ hθ y hy ↦ (hslice θ hθ y hy).1)
    exact ⟨u,⟨huS,hu2,hui,huF,huN⟩,fun R ↦ lift_even_rotation_ae u hu2 hui (fun t ↦ ce t) huF R⟩
  · intro i
    exact angularFourier_unitBall_of_typeOne_slices (F i) (hFc i) (hF i) C hC
      (fun θ hθ y hy ↦ (hslice θ hθ y hy).2 i)

/-- A radial angular profile determines a rotation-invariant L² class. -/
theorem radial_angular_lift_rotation_ae {d : ℕ} (u : Ambient d → ℂ) (hu2 : MemLp u 2 volume)
    (hui : Integrable u) (e : ℝ → ℂ)
    (he : ∀ ξ : Ambient d, angularFourier u ξ = e ‖ξ‖)
    (R : Ambient d ≃ₗᵢ[ℝ] Ambient d) : (u ∘ R) =ᵐ[volume] u :=
  lift_even_rotation_ae u hu2 hui e he R

end TuranConvex
