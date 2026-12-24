module

public import TuranConvex.ManuscriptScaledCapRadialWeightRow
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptCentralLatitudeMaskedRowContinuous
import TuranConvex.ManuscriptCentralLatitudeCompactProductIntegrable
import TuranConvex.ManuscriptActualCentralMaskedLatitudeReweight

open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace TuranConvex

/-- True central row of the actual spherical Haar latitude measure,
with transverse averaging moved outside. The central mask is
supported strictly inside [-1,1], so the original density can be
treated by a genuine bounded compact row, not a singular estimate. -/
public theorem manuscript_actual_central_masked_latitude_integral_transverse_first
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2≤Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖=1)
    (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let n := Module.finrank ℝ W-1
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    let σ := (volume : Measure W).toSphere
    let ri := (volume : Measure ℝ).restrict (Ioo (-1:ℝ) 1)
    let F := fun v : S × ℝ =>
      ((k v.2)^n/k v.2) • (manuscriptLatitudeCentralMask v.2 •
        f (v.2 • θ+k v.2 • (v.1.val:E)))
    Integrable F (σ.prod ri) ∧ (∀ η : S, Integrable (fun y => F (η,y)) ri) ∧
      (∫ w : sphere (0:E) 1, manuscriptLatitudeCentralMask (inner ℝ θ w.val) •
        f w.val ∂(volume : Measure E).toSphere)=
      ∫ η : S, ∫ y, F (η,y) ∂ri ∂σ := by
  intro W S n k σ ri F
  let g := fun v : S × ℝ => f (v.2 • θ+k v.2 • (v.1.val:E))
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hv₀ : Continuous (fun η : S => (η.val:E)) :=
    (continuous_subtypeVal : Continuous (fun y : W => (y:E))).comp continuous_subtypeVal
  have hg : Continuous g :=
    hf.comp ((continuous_snd.smul continuous_const).add
      ((hk.comp continuous_snd).smul (hv₀.comp continuous_fst)))
  have hF : Continuous F := manuscript_central_latitude_masked_row_continuous n g hg
  have hS : IsCompact (Set.univ : Set S) :=
    isCompact_iff_isCompact_univ.mp (isCompact_sphere (0:W) 1)
  obtain ⟨hI,hAll⟩ := manuscript_central_latitude_compact_product_integrable hS σ F hF
  exact ⟨hI,hAll,manuscript_actual_central_masked_latitude_reweight hDim θ hθ f hf hI⟩

end TuranConvex
