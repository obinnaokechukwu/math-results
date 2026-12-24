module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.ManuscriptActualLatitudeIntegrableAngularRows

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- The literal dimension and radial factors cancel in the true actual physical latitude sector integral. -/
public theorem manuscript_actual_latitude_weighted_sector_cancellation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2 ≤ Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖ = 1) (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let σ := (volume : Measure W).toSphere
    let Y := Ioo (-1:ℝ) 1
    let m := Module.finrank ℝ W-1
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let β := (volume.restrict Y).withDensity (fun y => ENNReal.ofReal ((k y)^m/k y))
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let X := fun (ω : S) (z : ℝ × ℝ) => z.1 • θ+z.2 • (ω.val:E)
    let G := fun z : ℝ × S => f (z.1 • θ+k z.1 • (z.2.val:E))
    let _a : ℝ := 1/((m:ℝ)+2)
    (Module.finrank ℝ E:ℂ) *
      (∫ ω : S, (∫ z in V, z.2^m • f (‖X ω z‖⁻¹ • X ω z)) ∂σ) =
      ∫ y, (∫ ω : S, G (y,ω) ∂σ) ∂β := by
  intro W S σ Y m k β V X G a
  let D := Module.finrank ℝ E
  have hRank : Module.finrank ℝ W+1 = D :=
    (manuscript_spherical_axis_tangent_haar θ hθ).1
  have hm : m+2 = D := by
    change Module.finrank ℝ W-1+2 = D
    change 2 ≤ D at hDim
    omega
  have hmR : (D:ℝ) = (m:ℝ)+2 := by
    rw [← hm,Nat.cast_add,Nat.cast_ofNat]
  have hReal : (D:ℝ)*a = 1 := by
    change (D:ℝ)*(1/((m:ℝ)+2)) = 1
    rw [hmR,one_div,mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) zero_lt_two).ne']
  have hCancel : (D:ℂ)*(a:ℂ) = 1 := by
    have h := congrArg Complex.ofReal hReal
    simpa only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one] using h
  obtain ⟨hG,hF⟩ := manuscript_actual_latitude_integrable_angular_rows θ hθ f hf
  have hSwap : (∫ ω : S, (∫ y, G (y,ω) ∂β) ∂σ) =
      ∫ y, (∫ ω : S, G (y,ω) ∂σ) ∂β :=
    (integral_prod_symm G hG).symm.trans (integral_prod G hG)
  calc
    _ = (D:ℂ) * (∫ ω : S, a • (∫ y, G (y,ω) ∂β) ∂σ) :=
      congrArg (fun z : ℂ => (D:ℂ)*z) (integral_congr_ae (Filter.Eventually.of_forall hF))
    _ = ∫ ω : S, (∫ y, G (y,ω) ∂β) ∂σ := by
      let J := fun ω : S => ∫ y, G (y,ω) ∂β
      have hJ : (∫ ω : S, a • J ω ∂σ) = a • ∫ ω : S, J ω ∂σ :=
        integral_smul a J
      change (D:ℂ) * (∫ ω : S, a • J ω ∂σ) = _
      rw [hJ,Complex.real_smul,← mul_assoc,hCancel,one_mul]
    _ = _ := hSwap

end TuranConvex
