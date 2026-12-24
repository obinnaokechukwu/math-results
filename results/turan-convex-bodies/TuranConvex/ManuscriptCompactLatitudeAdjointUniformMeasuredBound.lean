module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptCompactLatitudeOscillationIBPNormBound
import TuranConvex.ManuscriptCompactLatitudeOscillationIBPIterate
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Metric Set MeasureTheory
open scoped ContDiff
namespace TuranConvex

/-- Actual scalar IBP plus its proved support propagation and the uniform
compact measured bound for the jointly continuous adjoint rows.
The rows, scalar phase inverse, and scalar smoothness are exactly the
output of the original joint row construction; the estimate retains
the actual admissible compact subset and actual amplitude support. -/
public theorem manuscript_compact_latitude_adjoint_uniform_measured_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K V : Set E) (hK : IsCompact K) (hVK : V⊆K) (l u : ℝ)
    (φ : ℝ × E → ℝ) (a : ℝ × E → ℂ) (γ : ℝ × E → ℝ)
    (F : ℕ → ℝ × E → ℂ) (hF : ∀ j : ℕ, Continuous (F j))
    (hSmooth : ∀ p : E, ContDiff ℝ 1 (fun x : ℝ => φ (x,p)) ∧
      (∀ n : ℕ, ContDiff ℝ n (fun x : ℝ => γ (x,p))) ∧
      (∀ n : ℕ, ContDiff ℝ n (fun x : ℝ => a (x,p))))
    (hInverse : ∀ p ∈ V, ∀ x ∈ tsupport (fun x : ℝ => a (x,p)),
      deriv (fun y : ℝ => φ (y,p)) x*γ (x,p)=1)
    (hRows : ∀ p : E, ∀ j : ℕ, (fun x : ℝ => F j (x,p)) =
      Nat.rec (fun x : ℝ => a (x,p))
        (fun _ b => deriv (fun x => Complex.ofReal (γ (x,p))*b x)) j)
    (hSupp : ∀ p ∈ V, tsupport (fun x : ℝ => a (x,p)) ⊆ Icc l u) :
    ∀ j : ℕ, ∃ C ≥ 0, ∀ p ∈ V, ∀ ν : ℝ,
      |ν|^j * ‖∫ x : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*Complex.ofReal (φ (x,p))) *
        a (x,p)‖ ≤ C := by
  intro j
  have hFC : Continuous (fun v => ‖F j v‖) := (hF j).norm
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hFC.continuousOn
  let M₀ := max M 0
  have hM₀ : 0≤M₀ := le_max_right _ _
  let μ := (volume : Measure ℝ).restrict (Icc l u)
  let C := M₀*μ.real univ
  refine ⟨C,mul_nonneg hM₀ (by exact ENNReal.toReal_nonneg),?_⟩
  intro p hp ν
  let f := fun x : ℝ => a (x,p)
  let ψ := fun x : ℝ => φ (x,p)
  let γ₀ := fun x : ℝ => γ (x,p)
  let F₀ : ℕ → ℝ → ℂ := Nat.rec f
    (fun _ b => deriv (fun x => Complex.ofReal (γ₀ x)*b x))
  have hFibre (k : ℕ) : (fun x : ℝ => F k (x,p))=F₀ k := hRows p k
  have hSc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hSupp p hp)
  have hInv (x : ℝ) (hx : x ∈ tsupport f) : deriv ψ x*γ₀ x=1 := hInverse p hp x hx
  obtain ⟨hψ,hγ₀,hf⟩ := hSmooth p
  have hIter := (manuscript_compact_latitude_oscillation_ibp_iterate ψ γ₀ f ν
    hψ hγ₀ hf hSc hInv j).1
  have hSub : tsupport (F₀ j) ⊆ Icc l u := hIter.trans (hSupp p hp)
  have hScalar := manuscript_compact_latitude_oscillation_ibp_norm_bound ψ γ₀ f ν
    hψ hγ₀ hf hSc hInv j
  refine hScalar.trans ?_
  have hRe : (∫ x : ℝ, ‖F₀ j x‖) = ∫ x in Icc l u, ‖F₀ j x‖ := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x∈Icc l u
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change ‖F₀ j x‖ = 0
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hSub ht)),norm_zero]
  have hBound : ∀ᵐ x ∂μ, ‖F₀ j x‖≤M₀ := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc l u))] with x hx
    rw [← congrFun (hFibre j) x]
    have hh : ‖‖F j (x,p)‖‖≤M := hM (x,p) ⟨hx,hVK hp⟩
    have hm : ‖F j (x,p)‖≤M :=
      by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hh
    exact hm.trans (le_max_left _ _)
  have hCont : Continuous (fun x : ℝ => ‖F₀ j x‖) := by
    rw [← hFibre j]
    exact ((hF j).comp (continuous_id.prodMk continuous_const)).norm
  have hI : Integrable (fun x : ℝ => ‖F₀ j x‖) μ :=
    hCont.continuousOn.integrableOn_compact isCompact_Icc
  rw [hRe]
  calc
    _ ≤ ∫ x : ℝ, M₀ ∂μ := integral_mono_ae hI (integrable_const _) hBound
    _ = C := by rw [integral_const,smul_eq_mul,mul_comm]


end TuranConvex
