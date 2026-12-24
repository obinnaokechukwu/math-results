module
public import TuranConvex.Interface
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Completeness
public section
open MeasureTheory Filter
open scoped Topology
namespace TuranConvex

/-- On the fixed half-support interval, a pointwise limit of squared transforms of bounded L²
factors is the squared transform of a single compactly supported L² density. -/
theorem halfSupport_fourier_sq_weak_limit
    (a : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (-1:ℝ) 1))) (B : ℝ)
    (hB : ∀ n, ‖a n‖ ≤ B) (F : ℝ → ℝ)
    (hF : ∀ t : ℝ, Tendsto
      (fun n ↦ ‖∫ x in Set.Icc (-1:ℝ) 1, a n x * Complex.exp (-Complex.I * (t*x : ℝ))‖^2)
      atTop (𝓝 (F t))) :
    ∃ g : ℝ → ℂ, tsupport g ⊆ Set.Icc (-1:ℝ) 1 ∧ MemLp g 2 volume ∧
      ∀ t : ℝ, F t = ‖∫ x : ℝ, g x * Complex.exp (-Complex.I * (t*x : ℝ))‖^2 := by
  classical
  let s := Set.Icc (-1:ℝ) 1
  let μ := volume.restrict s
  let H := Lp ℂ 2 μ
  let R := InnerProductSpace.toDual ℂ H
  let A := fun n : ℕ ↦ (R (a n) : H → ℂ)
  have hc := ContinuousLinearMap.isCompact_image_coe_closedBall (0 : StrongDual ℂ H) B
  have hmem : ∀ n : ℕ, A n ∈ ((↑) : StrongDual ℂ H → H → ℂ) '' Metric.closedBall 0 B := by
    intro n
    exact ⟨R (a n),by simpa [R,Metric.mem_closedBall] using hB n,rfl⟩
  obtain ⟨_,⟨T,_,rfl⟩,hT⟩ := hc.exists_clusterPt (f:=map A atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hmem)))
  let u := R.symm T
  let g : ℝ → ℂ := s.indicator (fun x ↦ u x)
  have hg : tsupport g ⊆ s := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    exact (Function.mem_support.mp hx) (Set.indicator_of_notMem hn _)
  refine ⟨g,hg,(memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp u),?_⟩
  intro t
  let k := fun x : ℝ ↦ Complex.exp (-Complex.I * (t*x : ℝ))
  let v := fun x : ℝ ↦ star (k x)
  have hcts : Continuous v := by dsimp [v,k]; fun_prop
  have hv : MemLp v 2 μ := by
    apply MemLp.of_bound hcts.aestronglyMeasurable 1
    exact Eventually.of_forall fun x ↦ by simp [v,k,Complex.norm_exp,Complex.mul_re]
  let w : H := hv.toLp v
  have Hinner (b : H) : ‖inner ℂ b w‖ = ‖∫ x, b x * k x ∂μ‖ := by
    rw [norm_inner_symm, L2.inner_def]
    congr 1; apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    change inner ℂ (hv.toLp v x) (b x) = b x*k x
    rw [hx,RCLike.inner_apply]
    simp [v]
  let E := fun f : H → ℂ ↦ ‖f w‖^2
  have hcont : Continuous E := ((continuous_apply w).norm).pow 2
  have hcl : MapClusterPt (E T) atTop (E ∘ A) :=
    MapClusterPt.continuousAt_comp hcont.continuousAt hT
  have hlim : Tendsto (E ∘ A) atTop (𝓝 (F t)) := by
    apply (hF t).congr
    intro n
    change ‖∫ x, (a n) x*k x ∂μ‖^2 = ‖inner ℂ (a n) w‖^2
    rw [Hinner]
  have hid := eq_of_nhds_neBot (hcl.clusterPt.mono hlim).neBot
  have hphys : (∫ x, g x*k x) = ∫ x, u x*k x ∂μ := by
    simp_rw [g,←Set.indicator_mul_left s _ k]
    exact integral_indicator measurableSet_Icc
  change F t = ‖∫ x, g x*k x‖^2
  rw [hphys,←Hinner,←hid]
  change ‖T w‖^2 = ‖(R (R.symm T)) w‖^2
  rw [R.apply_symm_apply]
end TuranConvex
