module
public import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_rectangle_continuous_iterated_swap
    (G : ℝ → ℝ → ℂ) (hG : Continuous (Function.uncurry G))
    (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, G x y) = ∫ y in c..d, ∫ x in a..b, G x y :=
  intervalIntegral_intervalIntegral_swap
    ((hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

public theorem manuscript_rectangle_join_iterated_identities
    (P G : ℝ → ℝ → ℂ) (hP : Continuous (Function.uncurry P))
    (hG : Continuous (Function.uncurry G)) (a b c d : ℝ)
    (hH : ∀ x, (∫ y in c..d, G x y) = P x d - P x c)
    (hV : ∀ y, (∫ x in a..b, G x y) = (P b y - P a y) * Complex.I) :
    (∫ x in a..b, P x d) - (∫ x in a..b, P x c) =
      ∫ y in c..d, (P b y - P a y) * Complex.I := by
  have hProw (y : ℝ) : IntervalIntegrable (fun x : ℝ => P x y) volume a b :=
    (hP.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  calc
    _ = ∫ x in a..b, P x d - P x c :=
      (intervalIntegral.integral_sub (hProw d) (hProw c)).symm
    _ = ∫ x in a..b, ∫ y in c..d, G x y :=
      intervalIntegral.integral_congr (fun x _ => (hH x).symm)
    _ = ∫ y in c..d, ∫ x in a..b, G x y :=
      manuscript_rectangle_continuous_iterated_swap G hG a b c d
    _ = _ := intervalIntegral.integral_congr (fun y _ => hV y)

end TuranConvex
