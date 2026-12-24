module
public import Mathlib.Topology.Bases
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_ae_zero_on_open_union
    {X ι : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (D : ι → Set X) (hopen : ∀ i, IsOpen (D i))
    (hzero : ∀ i, f =ᵐ[μ.restrict (D i)] (fun _ => 0)) :
    f =ᵐ[μ.restrict (⋃ i, D i)] (fun _ => 0) := by
  obtain ⟨T, hc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable D hopen
  let _ : Countable T := hc.to_subtype
  have H (i : T) : ∀ᵐ x ∂μ, x ∈ D i.val → f x = 0 :=
    (ae_restrict_iff' (hopen i.val).measurableSet).mp (hzero i.val)
  apply (ae_restrict_iff' (isOpen_iUnion hopen).measurableSet).mpr
  filter_upwards [ae_all_iff.mpr H] with x hx hmem
  rw [← hT] at hmem
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hmem
  exact hx ⟨i, hi⟩ hxi

end TuranConvex
