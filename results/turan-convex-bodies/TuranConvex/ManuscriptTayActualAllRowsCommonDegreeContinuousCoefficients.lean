module

public import TuranConvex.ManuscriptTayActualBallProfilePaddingNormalization
public import TuranConvex.ManuscriptTayRadialCoefficientsUniformContinuityOfDecay
import Mathlib.Data.Finset.Lattice.Fold

open MeasureTheory Metric Set
open scoped BigOperators Topology

namespace TuranConvex

/-- Claim 2 and the actual measured Claim 3 rows compose into the
single finite-dimensional profile space through a prescribed Taylor
order. Each row's unnormalized physical polynomial is padded to the
maximum of the finitely many degrees and normalized on the same
fixed axis. Uniform continuity then follows from the actual weighted
norm and physical Parseval, not from a chosen continuous latitude or
polynomial witness. -/
public theorem manuscript_tay_actual_all_rows_common_degree_continuous_coefficients
    (d k : ℕ)
    (e : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1)
    (F : Fin k → sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ → ℂ)
    (C : Fin k → ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let b := (volume : Measure E).real (closedBall (0:E) 1)
    (∀ j θ, Measurable (F j θ)) →
    (∀ j t, Continuous (fun θ : S => F j θ t)) →
    (∀ j θ (t : ℝ), 0≤t →
      ‖F j θ t‖≤C j*Real.sqrt (((1+t)^(d+2))⁻¹)) →
    (∀ j, ∃ n : ℕ, ∀ θ : S, ∃ q : Fin (n+1) → ℝ, ∀ t : ℝ,
      F j θ t=compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) n q) (t • (θ:E))) →
    ∃ r : ℕ, ∃ q : Fin k → S → Fin (r+1) → ℝ,
      (∀ j i, UniformContinuous (fun θ => q j θ i)) ∧
      ∀ j θ (t : ℝ), F j θ t=Complex.ofReal b⁻¹*
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q j θ)) (t • (e:E)) := by
  classical
  intro E S b hM hCont hDecay hRep
  choose N hN using hRep
  let r : ℕ := Finset.univ.sup N
  have hR (j : Fin k) : N j ≤ r :=
    Finset.le_sup (f := N) (Finset.mem_univ j)
  have he : ‖(e:E)‖=1 := mem_sphere_zero_iff_norm.mp e.property
  let P := fun (a : Fin (r+1) → ℝ) (t : ℝ) =>
    Complex.ofReal b⁻¹*compareShapeVariation_manuscriptLiteralFourier
      (manuscriptBallPolynomialDensity (d+1) r a) (t • (e:E))
  have hLift (j : Fin k) (θ : S) :
      ∃ Q : Fin (r+1) → ℝ, ∀ t : ℝ, F j θ t=P Q t := by
    obtain ⟨a,ha⟩ := hN j θ
    obtain ⟨A,hA⟩ := manuscript_tay_actual_ball_density_zero_pad (d+1) (N j) r (hR j) a
    have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    refine ⟨fun i => b*A i,fun t => ?_⟩
    calc
      F j θ t = compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r A) (t • (θ:E)) := by
        rw [hA]
        exact ha t
      _ = P (fun i => b*A i) t :=
        (manuscript_tay_actual_normalized_ball_profile_fixed_axis (d+1) r A
          (e:E) (θ:E) he hθ t).symm
  choose q hq using hLift
  refine ⟨r,q,?_,hq⟩
  intro j i
  exact manuscript_tay_radial_coefficients_uniform_continuity_of_decay d r e
    (C j) (F j) (q j) (hM j) (hCont j) (hDecay j) (hq j) i

end TuranConvex
