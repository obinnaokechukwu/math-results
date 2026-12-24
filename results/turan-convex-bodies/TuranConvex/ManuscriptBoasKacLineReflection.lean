module
public import TuranConvex.ManuscriptBoasKacLineReflectionInterval
public import TuranConvex.ManuscriptBoasKacLineReflectionHaar

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boas_kac_line_reflection :
    MeasurePreserving (fun x : ℝ => -x)
      (volume.restrict (Icc (-1 : ℝ) 1)) (volume.restrict (Icc (-1 : ℝ) 1)) :=
  Eq.mp (congrArg (fun S : Set ℝ => MeasurePreserving (fun x : ℝ => -x)
      (volume.restrict S) (volume.restrict (Icc (-1 : ℝ) 1)))
        manuscript_boas_kac_line_reflection_interval)
    (manuscript_boas_kac_line_reflection_haar.restrict_preimage
      (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)))

end TuranConvex
