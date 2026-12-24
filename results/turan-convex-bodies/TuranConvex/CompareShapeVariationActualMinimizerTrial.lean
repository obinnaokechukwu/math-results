module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import TuranConvex.CompareShapeVariationOriginalBodyRadialOpening
import TuranConvex.CompareShapeVariationPhysicalTangentChart

public section
namespace TuranConvex

theorem compareShapeVariation_actualRadialMinimizerTrial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ z ∈ K, -z ∈ K) (hInterior : (interior K).Nonempty)
    (θ g : E) (hθ : ‖θ‖ = 1) (hg : inner ℝ θ g = 0)
    (L C s : ℝ) (hL : 0 ≤ L) (hC : 4*L ≤ C)
    (hSmall : C * |s| ≤ (1:ℝ)/2) (hgSize : ‖g‖ ≤ C * |s|)
    (hHalf : (1:ℝ)/2 ≤ sSup ((fun z : E => inner ℝ z θ) '' K))
    (hLip : ∀ v : E, ‖v‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' K) - sSup ((fun z : E => inner ℝ z v) '' K)
        ≤ L * |s| * ‖θ-v‖) :
    let H := fun x : E => sSup ((fun u : E => inner ℝ u x) '' K)
    let chart := fun z : E => z + Real.sqrt (1-‖z‖^2) • θ
    let Q := fun z : E => H (chart z)/Real.sqrt (1-‖z‖^2)
    ∃ z : E, inner ℝ θ z = 0 ∧ ‖z‖ ≤ C * |s| ∧
      ‖chart z‖ = 1 ∧ ‖chart (-g)‖ = 1 ∧ Q z ≤ Q (-g) ∧
      ∀ r : ℝ, 0 ≤ r → (r • θ ∈ K ↔ r ≤ Q z) := by
  let H := fun x : E => sSup ((fun u : E => inner ℝ u x) '' K)
  let chart := fun z : E => z + Real.sqrt (1-‖z‖^2) • θ
  let Q := fun z : E => H (chart z)/Real.sqrt (1-‖z‖^2)
  obtain ⟨ω,hω,hpos,hloc,hmin,hray⟩ :=
    compareShapeVariation_originalBodyRadialOpening K hK hc hSym hInterior θ hθ L s hL
      hHalf hLip
  let c := inner ℝ θ ω
  let z := ω-c • θ
  have hzCov : inner ℝ θ z = 0 ∧ ‖z‖ ≤ ‖θ-ω‖ ∧ ‖z‖^2 < 1 ∧
      Real.sqrt (1-‖z‖^2) = c ∧ ω = chart z :=
    compareShapeVariation_positiveNormal_tangentChart θ ω hθ hω hpos
  obtain ⟨hzOrth,hzDist,_,hzCos,hωChart⟩ := hzCov
  have hzSize : ‖z‖ ≤ C * |s| :=
    (hzDist.trans hloc).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg s))
  have hgn : ‖-g‖ ≤ (1:ℝ)/2 := by rw [norm_neg]; exact hgSize.trans hSmall
  have hgSq : ‖-g‖^2 < 1 :=
    ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hgn).trans_lt (by norm_num)
  have hgOrth : inner ℝ θ (-g) = 0 := by rw [inner_neg_right, hg, neg_zero]
  obtain ⟨hgPos, hgUnit, hgCos⟩ :=
    compareShapeVariation_tangentChart_trialNormal θ (-g) hθ hgOrth hgSq
  have hqz : Q z = H ω / inner ℝ θ ω := by
    change H (chart z)/Real.sqrt (1-‖z‖^2) = _
    rw [← hωChart,hzCos]
  have hqt : Q (-g) = H (chart (-g))/inner ℝ θ (chart (-g)) := by
    change H (chart (-g))/Real.sqrt (1-‖-g‖^2) = _
    rw [hgCos]
  have hcgt : 0 < inner ℝ θ (chart (-g)) := by rw [hgCos]; exact hgPos
  have hw : ‖chart z‖ = 1 := by rw [← hωChart]; exact hω
  refine ⟨z,hzOrth,hzSize,hw,hgUnit,?_,?_⟩
  · change Q z ≤ Q (-g)
    rw [hqz,hqt]
    exact hmin _ hgUnit hcgt
  · intro r hr
    change (r • θ ∈ K ↔ r ≤ Q z)
    rw [hqz]
    exact hray r hr

end TuranConvex
