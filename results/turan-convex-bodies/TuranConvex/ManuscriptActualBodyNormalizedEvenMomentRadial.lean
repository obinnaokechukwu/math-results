module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualOriginalBodyNormalizedVolume
import TuranConvex.ManuscriptBodyDirectionalMomentRadialPolar
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set

namespace TuranConvex

/-- The literal normalized finite moment in TeX lines 1011–1016, with the
same body's gauge radius and support function. No radial chart or
polar normalization is assumed separately. -/
public theorem manuscript_actual_body_normalized_even_moment_radial
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hConv : Convex ℝ X) (hSym : ∀ x ∈ X, -x ∈ X)
    (hI : (interior X).Nonempty)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let S := sphere (0 : E) 1
    let R : S → ℝ := fun θ => (gauge X (θ : E))⁻¹
    let h : ℝ := sSup ((fun y => inner ℝ (v : E) y) '' X)
    (∫ x in X, (inner ℝ (v : E) x)^(2*j) ∂μ) / (μ.real X * h^(2*j)) =
      ((d+1 : ℝ) / (d+1+(2*j : ℕ) : ℝ) *
        (∫ θ : S, (R θ)^(d+1+2*j) * (inner ℝ (v : E) (θ : E))^(2*j) ∂σ)) /
      ((∫ θ : S, (R θ)^(d+1) ∂σ) * h^(2*j)) := by
  intro E μ σ S R h
  let b := μ.real (closedBall (0 : E) 1)
  let n := 2*j
  let A := ∫ θ : S, (R θ)^(d+1+n) * (inner ℝ (v : E) (θ : E))^n ∂σ
  let A₀ := ∫ θ : S, (R θ)^(d+1) ∂σ
  obtain ⟨_,hb,_,hVol,hR,hRC,hRay,_⟩ :=
    manuscript_actual_original_body_normalized_volume X hX hConv hSym hI
  have hv : μ.real X = A₀ * b := (div_eq_iff hb.ne').mp hVol
  have h0 : (0 : E) ∈ X := by
    have h := (hRay v 0 le_rfl).2 ((hR v).le)
    simpa only [zero_smul] using h
  have hMom : (∫ x in X, (inner ℝ (v : E) x)^n ∂μ) =
      ((d+1 : ℝ) * b / (d+1+n : ℝ)) * A :=
    manuscript_body_directional_moment_radial_polar X hX h0 R hRC hR
      (fun θ r hr => hRay θ r hr.le) (v : E) n
  let C : ℝ := ((d+1 : ℝ) / (d+1+n : ℝ)) * A
  have hn : (∫ x in X, (inner ℝ (v : E) x)^n ∂μ) = b * C := by
    rw [hMom]
    dsimp only [C]
    ring
  have hd : μ.real X * h^n = b * (A₀ * h^n) := by rw [hv]; ring
  have H : (∫ x in X, (inner ℝ (v : E) x)^n ∂μ) / (μ.real X * h^n) =
      C / (A₀ * h^n) := by
    rw [hn,hd,mul_div_mul_left _ _ hb.ne']
  simpa only [C,n] using H

end TuranConvex
