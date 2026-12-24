module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import TuranConvex.ManuscriptActualOriginalWeightedCommonEvenV

open MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Pointwise ContDiff

namespace TuranConvex

public theorem manuscript_actual_original_weighted_common_even_V_export (d r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : Set E), IsCompact K → (∀ x ∈ K, -x ∈ K) →
        closedBall (0 : E) (1/2) ⊆ K → K ⊆ closedBall (0 : E) 2 →
        0 < μ.real K →
        ∀ f : E → ℂ, Continuous f → HasCompactSupport f →
          Function.support f ⊆ (2 : ℝ) • K →
          let F := compareShapeVariation_manuscriptLiteralFourier f
          let Θ := compareShapeVariation_manuscriptLiteralFourier
            (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
          let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
          let Z := fun ξ : E => (F ξ-(Θ ξ)^2)/(2*Θ ξ)
          let Zline := fun (θ : sphere (0 : E) 1) (t : ℝ) => Z ((t/h θ) • (θ : E))
          let Γ := fun θ =>
            (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
              (fun n => ‖iteratedDeriv n (Zline θ) 0‖)
          let omegaK := σ.withDensity (fun θ => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
          F 0 = 1 → (∀ ξ, (F ξ).im = 0) → Function.Even F →
          Continuous Γ ∧ Integrable Γ omegaK ∧
          ∃ V : E → ℝ, ContDiff ℝ ∞ V ∧ Function.Even V ∧ HasCompactSupport V ∧
            tsupport V ⊆ ball 0 (1/2) ∧ Integrable V ∧
            MemLp (fun x => (V x : ℂ)) 2 μ ∧ (∫ x, V x) = 0 ∧
            Real.sqrt (∫ x, (V x)^2) ≤ C * ∫ θ, Γ θ ∂omegaK ∧
            ∀ (θ : sphere (0 : E) 1) (n : ℕ), n ≤ 2*r →
              iteratedDeriv n (fun t : ℝ =>
                compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
                  ((t / h θ) • (θ : E))) 0 = iteratedDeriv n (Zline θ) 0 := manuscript_actual_original_weighted_common_even_V d r

end TuranConvex
