module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.Basic

open Set Metric
open scoped Topology

namespace TuranConvex

/-- The star extension of a genuine bijective normal chart on the frontier
is an ambient bijection, has exact gauge radius, and maps the closed unit
ball onto the same body. This site avoids a curved inverse or area theorem. -/
public theorem manuscript_star_chart_from_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K) (h0 : K ∈ 𝓝 (0:E))
    (G : E → E) (hG : BijOn G (sphere (0:E) 1) (frontier K)) :
    let T := fun x : E => ‖x‖ • G (‖x‖⁻¹ • x)
    Function.Bijective T ∧ (∀ x : E, gauge K (T x) = ‖x‖) ∧
      T '' closedBall (0:E) 1 = K := by
  intro T
  have hUnit (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hGauge (x : E) : gauge K (T x) = ‖x‖ := by
    by_cases hx : x = 0
    · subst x
      simp [T]
    · have hG1 := (gauge_eq_one_iff_mem_frontier hConv h0).2 (hG.1 (hUnit x hx))
      change gauge K (‖x‖ • G (‖x‖⁻¹ • x)) = ‖x‖
      rw [gauge_smul_of_nonneg (norm_nonneg x), smul_eq_mul, hG1, mul_one]
  have hInj : Function.Injective T := by
    intro x y hxy
    have hro : ‖x‖ = ‖y‖ := by rw [← hGauge x, hxy, hGauge y]
    by_cases hx : x = 0
    · subst x
      have hy : ‖y‖ = 0 := hro.symm.trans (norm_zero : ‖(0:E)‖ = 0)
      exact (norm_eq_zero.mp hy).symm
    · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hy : y ≠ 0 := norm_ne_zero_iff.mp (hro ▸ hr)
      have he : ‖x‖ • G (‖x‖⁻¹ • x) = ‖x‖ • G (‖y‖⁻¹ • y) := by
        change ‖x‖ • G (‖x‖⁻¹ • x) = ‖y‖ • G (‖y‖⁻¹ • y) at hxy
        calc
          _ = ‖y‖ • G (‖y‖⁻¹ • y) := hxy
          _ = _ := congrArg (fun r : ℝ => r • G (‖y‖⁻¹ • y)) hro.symm
      have hE := congrArg (fun z : E => ‖x‖⁻¹ • z) he
      simp only [inv_smul_smul₀ hr] at hE
      have hN := hG.2.1 (hUnit x hx) (hUnit y hy) hE
      calc
        x = ‖x‖ • (‖x‖⁻¹ • x) := (smul_inv_smul₀ hr x).symm
        _ = ‖x‖ • (‖y‖⁻¹ • y) := congrArg (fun z : E => ‖x‖ • z) hN
        _ = ‖y‖ • (‖y‖⁻¹ • y) := congrArg (fun r : ℝ => r • (‖y‖⁻¹ • y)) hro
        _ = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
  have hSurj : Function.Surjective T := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [T,hy]⟩
    · let r := gauge K y
      have ha : Absorbent ℝ K := absorbent_nhds_zero h0
      have hb : Bornology.IsVonNBounded ℝ K := IsCompact.isVonNBounded ℝ hK
      have hr : 0 < r := (gauge_pos ha hb).2 hy
      have hyF : r⁻¹ • y ∈ frontier K := by
        apply (gauge_eq_one_iff_mem_frontier hConv h0).1
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul]
        exact inv_mul_cancel₀ hr.ne'
      obtain ⟨ω,hω,hEq⟩ := hG.2.2 hyF
      have hn : ‖r • ω‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp hω, mul_one]
      refine ⟨r • ω, ?_⟩
      change ‖r • ω‖ • G (‖r • ω‖⁻¹ • (r • ω)) = y
      rw [hn, inv_smul_smul₀ hr.ne', hEq, smul_inv_smul₀ hr.ne']
  have hMem (x : E) : T x ∈ K ↔ ‖x‖ ≤ 1 := by
    have h := gauge_le_one_iff_mem_closure (x := T x) hConv h0
    rw [hGauge, hK.isClosed.closure_eq] at h
    exact h.symm
  refine ⟨⟨hInj,hSurj⟩, hGauge, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨x,hx,rfl⟩
    exact (hMem x).2 (mem_closedBall_zero_iff.mp hx)
  · intro y hy
    obtain ⟨x,rfl⟩ := hSurj y
    exact ⟨x, mem_closedBall_zero_iff.mpr ((hMem x).1 hy), rfl⟩

end TuranConvex
