module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanAngularEvenMomentRadialize
import TuranConvex.CompareShapeVariationManuscriptEuclideanAngularEvenMomentPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ENNReal
namespace TuranConvex

/-- Literal spherical moment constants in the actual cross functional:
they are strictly positive and independent of the unit direction, and
the normalized ball ratio is precisely lam/(lam+j), lam=D/2. -/
public theorem manuscript_actual_centre_spherical_moment_ratio
    (d j : ℕ) (e : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let c := ∫ θ:S,(inner ℝ (e:E) (θ:E))^(2*j) ∂σ
    let lam : ℝ := (d+1:ℝ)/2
    0<c ∧ ∀ θ:S,
      (∫ ω:S,(inner ℝ (θ:E) (ω:E))^(2*j) ∂σ)=c ∧
      (((d+1:ℝ)/(d+1+(2*j:ℕ):ℝ))*
        ∫ ω:S,(inner ℝ (θ:E) (ω:E))^(2*j) ∂σ)/c =
        lam/(lam+(j:ℝ)) := by
  intro E S μ σ c lam
  have hp := compareShapeVariation_manuscriptEuclideanAngularEvenMoment_pos
    (d+1) (Nat.succ_pos d) j e
  have hc : 0<c := by
    change 0 < ∫ ω:S,(inner ℝ (e:E) (ω:E))^(2*j) ∂σ
    change 0 < ∫ ω:S,(inner ℝ (ω:E) (e:E))^(2*j) ∂σ at hp
    simpa only [real_inner_comm (e:E)] using hp
  refine ⟨hc,fun θ=>⟨?_,?_⟩⟩
  · have h := compareShapeVariation_manuscriptEuclideanAngularEvenMoment_radialize
      (d+1) (Nat.succ_pos d) j e (θ:E)
    have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    change (∫ ω:S,(inner ℝ (θ:E) (ω:E))^(2*j) ∂σ)=c*‖(θ:E)‖^(2*j) at h
    rwa [hθ,one_pow,mul_one] at h
  · have h := compareShapeVariation_manuscriptEuclideanAngularEvenMoment_radialize
      (d+1) (Nat.succ_pos d) j e (θ:E)
    have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    change (∫ ω:S,(inner ℝ (θ:E) (ω:E))^(2*j) ∂σ)=c*‖(θ:E)‖^(2*j) at h
    rw [hθ,one_pow,mul_one] at h
    rw [h,mul_div_cancel_right₀ _ hc.ne']
    dsimp only [lam]
    push_cast
    have hD : 0 < (d:ℝ)+1+2*(j:ℝ) := by positivity
    have hlam : 0 < ((d:ℝ)+1)/2+(j:ℝ) := by positivity
    field_simp [hD.ne',hlam.ne']

end TuranConvex
