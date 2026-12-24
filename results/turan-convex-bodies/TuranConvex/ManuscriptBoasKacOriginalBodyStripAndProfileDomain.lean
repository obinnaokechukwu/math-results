module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Order.Compact

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_original_symmetric_body_support_forces_projected_strip
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1)))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Function.support f ⊆ (2 : ℝ) • K) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    ∀ x, 2*h < |inner ℝ e x| → f x = 0 := by
  let h := sSup ((fun y => inner ℝ e y) '' K)
  have hb : BddAbove ((fun y => inner ℝ e y) '' K) :=
    (hK.image (continuous_const.inner continuous_id)).bddAbove
  have hupper (y : EuclideanSpace ℝ (Fin (d+1))) (hy : y ∈ K) : inner ℝ e y ≤ h :=
    le_csSup hb ⟨y,hy,rfl⟩
  change ∀ x : EuclideanSpace ℝ (Fin (d+1)), 2*h < |inner ℝ e x| → f x = 0
  intro x hx
  by_contra hne
  obtain ⟨y,hy,hxy⟩ := Set.mem_smul_set.mp (hf (Function.mem_support.mpr hne))
  rw [← hxy] at hx
  have hneg := hupper (-y) (hSym y hy)
  rw [inner_neg_right] at hneg
  have hlo : -h ≤ inner ℝ e y := by simpa only [neg_neg] using neg_le_neg hneg
  have ha : |inner ℝ e y| ≤ h := abs_le.mpr ⟨hlo, hupper y hy⟩
  have hBound : |inner ℝ e ((2 : ℝ) • y)| ≤ 2*h := by
    rw [real_inner_smul_right, abs_mul, abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ha zero_le_two
  exact (not_lt_of_ge hBound) hx

public theorem manuscript_original_continuous_projected_profile_L1_L2
    (φ : ℝ → ℂ) (hC : Continuous φ) (hZeros : ∀ s : ℝ, 2 ≤ |s| → φ s = 0) :
    HasCompactSupport φ ∧ Integrable φ ∧ MemLp φ 2 volume := by
  have hSub : tsupport φ ⊆ Icc (-2 : ℝ) 2 := by
    apply closure_minimal _ isClosed_Icc
    intro s hs
    have ha : |s| ≤ 2 := by
      by_contra h
      exact (Function.mem_support.mp hs) (hZeros s (le_of_lt (lt_of_not_ge h)))
    exact abs_le.mp ha
  have hc : HasCompactSupport φ :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hSub
  exact ⟨hc,hC.integrable_of_hasCompactSupport hc,hC.memLp_of_hasCompactSupport hc⟩

end TuranConvex
