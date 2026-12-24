module
public import TuranConvex.ManuscriptLiteralFourierActualLpOnto

open MeasureTheory

namespace TuranConvex

@[expose] public noncomputable def manuscript_literalFourier_actual_Lp2_equiv (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearIsometryEquiv.ofSurjective (manuscript_literalFourier_actual_Lp2_isometry d)
    (manuscript_literalFourier_actual_Lp2_surjective d)

public theorem manuscript_literalFourier_actual_Lp2_equiv_apply
    (d : ℕ) (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    manuscript_literalFourier_actual_Lp2_equiv d u =
      manuscript_literalFourier_actual_Lp2_isometry d u := congrFun (LinearIsometryEquiv.coe_ofSurjective
      (manuscript_literalFourier_actual_Lp2_isometry d)
      (manuscript_literalFourier_actual_Lp2_surjective d)) u

public theorem manuscript_literalFourier_actual_Lp2_isometry_apply_equiv_symm
    (d : ℕ) (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    manuscript_literalFourier_actual_Lp2_isometry d
      ((manuscript_literalFourier_actual_Lp2_equiv d).symm u) = u := (manuscript_literalFourier_actual_Lp2_equiv_apply d _).symm.trans
    ((manuscript_literalFourier_actual_Lp2_equiv d).apply_symm_apply u)

end TuranConvex
