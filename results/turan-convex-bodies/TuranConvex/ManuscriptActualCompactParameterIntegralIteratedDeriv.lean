module

public import TuranConvex.ManuscriptRealParamPartial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace TuranConvex

/-- All-orders Euclidean parameter interchange for a finite measure
whose actual image lies almost everywhere in one compact set.
The original source space need not be compact; the same measure
provides local derivative domination and every integrable jet. -/
public theorem manuscript_actual_compact_parameter_integral_iterated_deriv
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (g : Y → E) (hg : Continuous g)
    (K₀ : Set E) (hK₀ : IsCompact K₀) (hAE : ∀ᵐ y ∂μ, g y ∈ K₀)
    (f : ℝ × E → F) (hf : ∀ n : ℕ, ContDiff ℝ n f) :
    let Pf := fun s : ℝ => ∫ y, f (s,g y) ∂μ
    ∀ j : ℕ, (∀ s : ℝ, iteratedDeriv j Pf s=
      ∫ y, iteratedDeriv j (fun u : ℝ => f (u,g y)) s ∂μ) ∧
      Continuous (iteratedDeriv j Pf) ∧
      ∀ s : ℝ, Integrable (fun y => iteratedDeriv j (fun u : ℝ => f (u,g y)) s) μ := by
  intro Pf
  let Fk : ℕ → ℝ × E → F := Nat.rec f (fun _ h => manuscriptRealParamPartial h)
  have hS (j n : ℕ) : ContDiff ℝ n (Fk j) := by
    induction j generalizing n with
    | zero => exact hf n
    | succ j ih =>
      apply manuscript_real_param_partial_contDiff
      rw [show (n:ℕ∞ω)+1=((n+1:ℕ):ℕ∞ω) by rw [Nat.cast_add,Nat.cast_one]]
      exact ih (n+1)
  have hCont (j : ℕ) (s : ℝ) : Continuous (fun y => Fk j (s,g y)) :=
    (hS j 0).continuous.comp (continuous_const.prodMk hg)
  have hMeas (j : ℕ) (s : ℝ) : AEStronglyMeasurable (fun y => Fk j (s,g y)) μ := by
    let _ : MeasurableSpace F := borel F
    let _ : BorelSpace F := ⟨rfl⟩
    let G : E → F := fun z => Fk j (s,z)
    have hG : Continuous G := (hS j 0).continuous.comp (continuous_const.prodMk continuous_id)
    refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
      ⟨(hCont j s).measurable.aemeasurable, G '' K₀, (hK₀.image hG).isSeparable, ?_⟩
    exact hAE.mono (fun y hy => ⟨g y, hy, rfl⟩)
  have hDer (j : ℕ) (s : ℝ) (y : Y) :
      HasDerivAt (fun u : ℝ => Fk j (u,g y)) (Fk (j+1) (s,g y)) s := by
    have hD : DifferentiableAt ℝ (Fk j) (s,g y) :=
      (hS j 1).differentiable one_ne_zero _
    change HasDerivAt _ (manuscriptRealParamPartial (Fk j) (s,g y)) s
    rw [manuscript_real_param_partial_eq_deriv _ _ _ hD]
    have hA : DifferentiableAt ℝ (fun u : ℝ => (u,g y)) s :=
      differentiableAt_id.prodMk (differentiableAt_const (g y))
    exact (hD.comp s hA).hasDerivAt
  have hFibre (j : ℕ) (s : ℝ) (y : Y) :
      iteratedDeriv j (fun u : ℝ => f (u,g y)) s=Fk j (s,g y) := by
    induction j generalizing s with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ,show iteratedDeriv j (fun u : ℝ => f (u,g y)) =
        (fun u : ℝ => Fk j (u,g y)) from funext ih]
      exact (hDer j s y).deriv
  have hI (j : ℕ) (s : ℝ) : Integrable (fun y => Fk j (s,g y)) μ := by
    let K : Set (ℝ × E) := ({s} : Set ℝ) ×ˢ K₀
    have hK : IsCompact K := isCompact_singleton.prod hK₀
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hS j 0).continuous.continuousOn
    refine (integrable_const C).mono' (hMeas j s) ?_
    exact hAE.mono (fun y hy => hC (s,g y) ⟨mem_singleton _,hy⟩)
  let P := fun (j : ℕ) (s : ℝ) => ∫ y, Fk j (s,g y) ∂μ
  have hPD (j : ℕ) (s : ℝ) : HasDerivAt (P j) (P (j+1) s) s := by
    let K : Set (ℝ × E) := closedBall s 1 ×ˢ K₀
    have hK : IsCompact K := (isCompact_closedBall _ _).prod hK₀
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hS (j+1) 0).continuous.continuousOn
    have hBound : ∀ᵐ y ∂μ, ∀ u ∈ closedBall s 1, ‖Fk (j+1) (u,g y)‖≤C :=
      hAE.mono (fun y hy u hu => hC (u,g y) ⟨hu,hy⟩)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (closedBall_mem_nhds s zero_lt_one)
      (Filter.Eventually.of_forall (hMeas j)) (hI j s)
      (hMeas (j+1) s) hBound (integrable_const C)
      (Filter.Eventually.of_forall (fun y u _ => hDer j u y))).2
  have hInt (j : ℕ) : iteratedDeriv j Pf=P j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext s
      rw [iteratedDeriv_succ,ih]
      exact (hPD j s).deriv
  intro j
  refine ⟨?_,?_,?_⟩
  · intro s
    rw [hInt]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y => (hFibre j s y).symm))
  · rw [hInt]
    exact continuous_iff_continuousAt.mpr (fun s => (hPD j s).continuousAt)
  · intro s
    exact (hI j s).congr (Filter.Eventually.of_forall (fun y => (hFibre j s y).symm))

end TuranConvex
