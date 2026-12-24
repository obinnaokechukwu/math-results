module

public import TuranConvex.CompareShapeVariationOriginalSupportHalfspaces
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.Compact

public section

open Set Metric Filter

namespace TuranConvex

/-- The actual positive-cosine support quotient attains its minimum
and gives the endpoint of the original body's nonnegative ray. -/
theorem compareShapeVariation_originalRadialQuotient_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (θ : E) (hθ : ‖θ‖ = 1)
    (hCont : ContinuousOn (fun ω : E => sSup ((fun z : E => inner ℝ z ω) '' K))
      (Metric.sphere (0 : E) 1))
    (hPos : ∀ ω : E, ‖ω‖ = 1 → 0 < sSup ((fun z : E => inner ℝ z ω) '' K)) :
    let H := fun ω : E => sSup ((fun z : E => inner ℝ z ω) '' K)
    ∃ ω : E, ‖ω‖ = 1 ∧ 0 < inner ℝ θ ω ∧
      (∀ v : E, ‖v‖ = 1 → 0 < inner ℝ θ v →
        H ω / inner ℝ θ ω ≤ H v / inner ℝ θ v) ∧
      ∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ H ω / inner ℝ θ ω) := by
  let H := fun ω : E => sSup ((fun z : E => inner ℝ z ω) '' K)
  let C := fun ω : E => inner ℝ θ ω
  let S := Metric.sphere (0 : E) 1
  let Q := fun ω : E => H ω / C ω
  change ∃ ω : E, ‖ω‖ = 1 ∧ 0 < C ω ∧
    (∀ v : E, ‖v‖ = 1 → 0 < C v → Q ω ≤ Q v) ∧
    ∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ Q ω)
  have hCS : IsCompact S := isCompact_sphere _ _
  have hθS : θ ∈ S := mem_sphere_zero_iff_norm.mpr hθ
  have hθPos : 0 < H θ := hPos θ hθ
  have hCθ : C θ = 1 := by
    change inner ℝ θ θ = 1
    rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hQθ : Q θ = H θ := by
    change H θ / C θ = H θ
    rw [hCθ, div_one]
  obtain ⟨w, hwS, hwMin⟩ := hCS.exists_isMinOn ⟨θ, hθS⟩ hCont
  have hwPos : 0 < H w := hPos w (mem_sphere_zero_iff_norm.mp hwS)
  have hMinH (z : E) (hz : z ∈ S) : H w ≤ H z := isMinOn_iff.mp hwMin z hz
  let ε := H w / H θ
  have hε : 0 < ε := div_pos hwPos hθPos
  have hεle : ε ≤ 1 := (div_le_iff₀ hθPos).2 (by rw [one_mul]; exact hMinH θ hθS)
  let U := S ∩ {z : E | ε ≤ C z}
  have hC : Continuous C := continuous_const.inner continuous_id
  have hCU : IsCompact U := hCS.inter_right (isClosed_le continuous_const hC)
  have hθU : θ ∈ U := by
    refine ⟨hθS, ?_⟩
    change ε ≤ C θ
    simpa only [hCθ] using hεle
  have hUpos (z : E) (hz : z ∈ U) : 0 < C z := hε.trans_le hz.2
  have hUS : U ⊆ S := fun _ hz => hz.1
  have hHU : ContinuousOn H U := hCont.mono hUS
  have hQU : ContinuousOn Q U :=
    hHU.div hC.continuousOn (fun z hz => (hUpos z hz).ne')
  obtain ⟨ω, hωU, hωMin⟩ := hCU.exists_isMinOn ⟨θ, hθU⟩ hQU
  have hωUnit : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hωU.1
  have hωPos : 0 < C ω := hUpos ω hωU
  have hωUpper : Q ω ≤ H θ := (isMinOn_iff.mp hωMin θ hθU).trans_eq hQθ
  have hGlobal (v : E) (hv : ‖v‖ = 1) (hvPos : 0 < C v) : Q ω ≤ Q v := by
    have hvS : v ∈ S := mem_sphere_zero_iff_norm.mpr hv
    by_cases hcut : ε ≤ C v
    · exact isMinOn_iff.mp hωMin v ⟨hvS, hcut⟩
    · have hh : C v * H θ < H w := (lt_div_iff₀ hθPos).1 (lt_of_not_ge hcut)
      have hlarge : H θ < Q v := by
        change H θ < H v / C v
        apply (lt_div_iff₀ hvPos).2
        rw [mul_comm (H θ) (C v)]
        exact hh.trans_le (hMinH v hvS)
      exact hωUpper.trans hlarge.le
  refine ⟨ω, hωUnit, hωPos, hGlobal, ?_⟩
  intro r hr
  change r • θ ∈ K ↔ r ≤ H ω / C ω
  constructor
  · intro hmem
    apply (le_div_iff₀ hωPos).2
    have hside := (compareShapeVariation_mem_originalSupportHalfspaces
      K hK hne hc (r • θ)).1 hmem ω hωUnit
    rw [real_inner_smul_left] at hside
    exact hside
  · intro hrBound
    apply (compareShapeVariation_mem_originalSupportHalfspaces K hK hne hc (r • θ)).2
    intro z hz
    change inner ℝ (r • θ) z ≤ H z
    rw [real_inner_smul_left]
    change r * C z ≤ H z
    by_cases hzPos : 0 < C z
    · exact (le_div_iff₀ hzPos).1 (hrBound.trans (hGlobal z hz hzPos))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hzPos)).trans (hPos z hz).le

end TuranConvex
