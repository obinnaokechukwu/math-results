module
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Complex.Basic

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_finite_closed_support_representative
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (S : Set X) (hS : MeasurableSet S) (hScl : IsClosed S)
    (hSfin : μ S ≠ ∞) (f : X → ℂ)
    (hf : MemLp f 2 μ) (hz : f =ᵐ[μ.restrict Sᶜ] (fun _ => 0)) :
    let g := S.indicator f
    g =ᵐ[μ] f ∧ tsupport g ⊆ S ∧ Integrable g μ ∧ MemLp g 2 μ := by
  classical
  let g := S.indicator f
  have ho : ∀ᵐ x ∂μ, x ∈ Sᶜ → f x = 0 :=
    (ae_restrict_iff' hS.compl).mp hz
  have hae : g =ᵐ[μ] f := by
    filter_upwards [ho] with x hx
    by_cases hm : x ∈ S
    · exact Set.indicator_of_mem hm _
    · rw [show g x = 0 from Set.indicator_of_notMem hm _, hx hm]
  have hSupp : tsupport g ⊆ S := by
    apply closure_minimal _ hScl
    intro x hx
    by_contra hNot
    exact (Function.mem_support.mp hx) (Set.indicator_of_notMem hNot _)
  let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hOn : IntegrableOn f S μ := (hf.restrict S).integrable (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  have hL1 : Integrable g μ := (integrable_indicator_iff hS).2 hOn
  exact ⟨hae, hSupp, hL1, (memLp_congr_ae hae).2 hf⟩

public theorem manuscript_ae_preserving_symmetry_of_representative
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {L : X → X}
    (hL : MeasurePreserving L μ μ) {f g : X → ℂ} (hg : g =ᵐ[μ] f)
    (hRot : (f ∘ L) =ᵐ[μ] f) :
    (g ∘ L) =ᵐ[μ] g :=
  (hL.quasiMeasurePreserving.ae_eq_comp hg).trans (hRot.trans hg.symm)

end TuranConvex
