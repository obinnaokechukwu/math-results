module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory
open scoped ENNReal

namespace TuranConvex

@[expose] public def manuscript_Lp2_integrable_submodule
    {X : Type*} [MeasurableSpace X] (μ : Measure X) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {g | Integrable (fun x => g x) μ}
  zero_mem' := by
    change Integrable (fun x => (0 : Lp ℂ 2 μ) x) μ
    have hz : Integrable (0 : X → ℂ) μ := integrable_zero X ℂ μ
    exact hz.congr (Lp.coeFn_zero ℂ 2 μ).symm
  add_mem' := by
    intro f g hf hg
    change Integrable (fun x => (f+g) x) μ
    exact (hf.add hg).congr (Lp.coeFn_add f g).symm
  smul_mem' := by
    intro c f hf
    change Integrable (fun x => (c • f) x) μ
    exact (hf.smul c).congr (Lp.coeFn_smul c f).symm

public theorem manuscript_Lp2_mem_integrable_submodule_iff
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u : Lp ℂ 2 μ) :
    u ∈ manuscript_Lp2_integrable_submodule μ ↔ Integrable (fun x => u x) μ := Iff.rfl

end TuranConvex
