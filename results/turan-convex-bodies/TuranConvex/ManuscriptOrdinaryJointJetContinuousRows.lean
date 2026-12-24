module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Data.Nat.Factorial.Basic

open MeasureTheory

namespace TuranConvex

public theorem manuscript_ordinary_joint_jet_continuous_rows
    {X : Type*} [TopologicalSpace X] (k : ℕ)
    (J : ℕ → ℝ×X → ℂ) (hJ : ∀ j, Continuous (J j)) :
    let F := fun (j : Fin k) (θ : X) (t : ℝ) =>
      (((j.val+1).factorial : ℝ)⁻¹) • J (j.val+1) (t,θ)
    (∀ (j : ℕ) (θ : X), Continuous (fun t : ℝ => J j (t,θ))) ∧
      (∀ (j : Fin k) (θ : X), Measurable (F j θ)) ∧
      ∀ (j : Fin k) (t : ℝ), Continuous (fun θ : X => F j θ t) := by
  intro F
  have hT (j : ℕ) (θ : X) : Continuous (fun t : ℝ => J j (t,θ)) := by
    have hMap : Continuous (fun t : ℝ => (t,θ)) :=
      continuous_id.prodMk continuous_const
    exact (hJ j).comp hMap
  refine ⟨hT,?_,?_⟩
  · intro j θ
    have hc : Continuous (fun _ : ℝ => (((j.val+1).factorial : ℝ)⁻¹)) :=
      continuous_const
    have hF : Continuous (fun t : ℝ =>
        (((j.val+1).factorial : ℝ)⁻¹) • J (j.val+1) (t,θ)) :=
      hc.smul (hT (j.val+1) θ)
    exact hF.measurable
  · intro j t
    have hc : Continuous (fun _ : X => (((j.val+1).factorial : ℝ)⁻¹)) :=
      continuous_const
    have hMap : Continuous (fun θ : X => (t,θ)) :=
      continuous_const.prodMk continuous_id
    have hA : Continuous (fun θ : X => J (j.val+1) (t,θ)) :=
      (hJ (j.val+1)).comp hMap
    exact hc.smul hA

end TuranConvex
