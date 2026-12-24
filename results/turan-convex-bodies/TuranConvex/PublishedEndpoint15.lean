module
public import TuranConvex.PublishedStatementSurface
import all TuranConvex.Interface
import all TuranConvex.TuranProducts

public section

namespace TuranPublished
open MeasureTheory
open scoped BigOperators RealInnerProductSpace Pointwise ComplexOrder
theorem turanConstant_bodyProduct {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    turanConstant ((2 : ℝ) • ((turanBodyProduct K L).1 : Set (Ambient (m + n)))) =
      turanConstant ((2 : ℝ) • (K.1 : Set (Ambient m))) *
        turanConstant ((2 : ℝ) • (L.1 : Set (Ambient n))) := by
  exact TuranConvex.turanConstant_bodyProduct K L

/-- The published ratio uses exactly the original proved product ratio. -/
private theorem publishedBodyProductRatio {m n : ℕ} (K : SymmetricBody m) (L : SymmetricBody n) :
    turanBodyRatio (turanBodyProduct K L) = turanBodyRatio K * turanBodyRatio L := by
  exact TuranConvex.turanBodyProduct_ratio K L

/-- The same positive-power ratio identity for the separately named recursive definition. -/
private theorem publishedPositivePowerRatio {d : ℕ} (K : SymmetricBody d) (r : ℕ) :
    turanBodyRatio (turanPositiveBodyPower K r) = (turanBodyRatio K) ^ (r + 1) := by
  induction r with
  | zero =>
    change turanBodyRatio K = turanBodyRatio K ^ 1
    rw [pow_one]
  | succ r ih =>
    change @turanBodyRatio (turanPositivePowerDim d r + d)
      (turanBodyProduct (turanPositiveBodyPower K r) K) = turanBodyRatio K ^ ((r + 1) + 1)
    rw [publishedBodyProductRatio, ih]
    exact (pow_succ (turanBodyRatio K) (r + 1)).symm

theorem planarStar_product_ratios_unbounded (M : ℝ) :
    ∃ (K : SymmetricBody 2) (r : ℕ),
      (K.1 : Set (Ambient 2)) = planarStarBody ∧
      M < turanBodyRatio (turanPositiveBodyPower K r) := by
  obtain ⟨K, r, hK, hr⟩ := TuranConvex.planarStar_product_ratios_unbounded M
  refine ⟨K, r, hK, ?_⟩
  rw [publishedPositivePowerRatio]
  rw [TuranConvex.turanPositiveBodyPower_ratio] at hr
  exact hr
end TuranPublished
