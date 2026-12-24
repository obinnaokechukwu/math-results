module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open Set Metric MeasureTheory

namespace TuranConvex

/-- Actual radial measure on the transverse space, with the spherical
variable outside the physical axial and transverse-radius product.
Both Fubini integrability and equality are transported by the literal
Haar chart, including the null missing transverse origin. -/
public theorem manuscript_transverse_polar_product_reassociated
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Nontrivial W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure W) [μ.IsAddHaarMeasure] (f : ℝ × W → ℂ)
    (hf : Integrable f ((volume : Measure ℝ).prod μ)) :
    let S := sphere (0:W) 1
    let R := Ioi (0:ℝ)
    let ρ := Measure.volumeIoiPow (Module.finrank ℝ W-1)
    let F := fun z : S × (ℝ × R) => f (z.2.1,z.2.2.val • (z.1:W))
    Integrable F (μ.toSphere.prod (volume.prod ρ)) ∧
    (∫ z, F z ∂(μ.toSphere.prod (volume.prod ρ))) =
      ∫ z, f z ∂((volume : Measure ℝ).prod μ) := by
  intro S R ρ F
  let σ := μ.toSphere
  let ν : Measure ℝ := volume
  let A := ({0}ᶜ : Set W)
  let μA : Measure A := μ.comap Subtype.val
  let H : A ≃ᵐ S × R := (homeomorphUnitSphereProd W).toMeasurableEquiv
  have hH : MeasurePreserving H μA (σ.prod ρ) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hIncl : MeasurePreserving (Subtype.val : A → W) μA μ := by
    have hm : MeasurableSet A := (measurableSet_singleton (0:W)).compl
    refine ⟨measurable_subtypeVal,?_⟩
    change (μ.comap (Subtype.val : A → W)).map (Subtype.val : A → W) = μ
    rw [map_comap_subtypeVal hm,restrict_compl_singleton]
  have hemb : MeasurableEmbedding (Subtype.val : A → W) :=
    MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:W)).compl
  let P : (S × R) → W := fun z => (H.symm z : W)
  have hP : MeasurePreserving P (σ.prod ρ) μ := hIncl.comp (MeasurePreserving.symm H hH)
  have heP : MeasurableEmbedding P := hemb.comp H.symm.measurableEmbedding
  let E₁ : S × (ℝ × R) ≃ᵐ (S × ℝ) × R := MeasurableEquiv.prodAssoc.symm
  let E₂ : (S × ℝ) × R ≃ᵐ (ℝ × S) × R :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl R)
  let E₃ : (ℝ × S) × R ≃ᵐ ℝ × (S × R) := MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving E₁ (σ.prod (ν.prod ρ)) ((σ.prod ν).prod ρ) :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc σ ν ρ)
  have h₂ : MeasurePreserving E₂ ((σ.prod ν).prod ρ) ((ν.prod σ).prod ρ) :=
    (Measure.measurePreserving_swap (μ := σ) (ν := ν)).prod (MeasurePreserving.id ρ)
  have h₃ : MeasurePreserving E₃ ((ν.prod σ).prod ρ) (ν.prod (σ.prod ρ)) :=
    measurePreserving_prodAssoc ν σ ρ
  let E := E₁.trans (E₂.trans E₃)
  have hE : MeasurePreserving E (σ.prod (ν.prod ρ)) (ν.prod (σ.prod ρ)) :=
    h₃.comp (h₂.comp h₁)
  let L := (Prod.map (id : ℝ → ℝ) P) ∘ E
  have hL : MeasurePreserving L (σ.prod (ν.prod ρ)) (ν.prod μ) :=
    ((MeasurePreserving.id ν).prod hP).comp hE
  have heId : MeasurableEmbedding (id : ℝ → ℝ) := MeasurableEmbedding.id
  have heL : MeasurableEmbedding L :=
    (heId.prodMap heP).comp E.measurableEmbedding
  have hEq : f ∘ L = F := by
    rfl
  have hfL : Integrable (f ∘ L) (σ.prod (ν.prod ρ)) :=
    hL.integrable_comp_of_integrable hf
  have hiL : (∫ z, (f ∘ L) z ∂(σ.prod (ν.prod ρ))) = ∫ z, f z ∂(ν.prod μ) :=
    hL.integral_comp heL f
  rw [hEq] at hfL hiL
  exact ⟨hfL,hiL⟩

end TuranConvex
