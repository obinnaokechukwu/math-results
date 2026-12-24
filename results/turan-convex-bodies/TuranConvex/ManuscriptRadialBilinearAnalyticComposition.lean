module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

open Set
open scoped BigOperators

namespace TuranConvex

/-- Entire compositions with the literal bilinear coordinate sum.
The odd alternative retains the first-harmonic coordinate multiplier. -/
public theorem manuscript_radial_bilinear_analytic_compositions
    {d : ℕ} (A D : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A univ) (hD : AnalyticOnNhd ℂ D univ) :
    let Q := fun z : Fin d → ℂ => ∑ j : Fin d, (z j)^2
    AnalyticOnNhd ℂ (fun z => A (Q z)) univ ∧
      ∀ k : Fin d, AnalyticOnNhd ℂ (fun z => z k * D (Q z)) univ := by
  let Q := fun z : Fin d → ℂ => ∑ j : Fin d, (z j)^2
  have hcoord (j : Fin d) (z : Fin d → ℂ) :
      AnalyticAt ℂ (fun w : Fin d → ℂ => w j) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).analyticAt z
  have hQ (z : Fin d → ℂ) : AnalyticAt ℂ Q z := by
    exact Finset.analyticAt_fun_sum Finset.univ (fun j _ => (hcoord j z).pow 2)
  exact ⟨fun z _ => (hA (Q z) (mem_univ _)).comp (hQ z),
    fun k z _ => (hcoord k z).mul ((hD (Q z) (mem_univ _)).comp (hQ z))⟩

end TuranConvex
