module
public import TuranConvex.ManuscriptLpTwoIntegrableSubmodule
public import TuranConvex.ManuscriptLiteralFourierAECongr
public import TuranConvex.LiteralFourierLinearity

open MeasureTheory

namespace TuranConvex

public noncomputable def manuscript_literalFourier_dense_linear_map
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume) :
    manuscript_Lp2_integrable_submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let D := manuscript_Lp2_integrable_submodule μ
  let rep (u : D) : E → ℂ := fun x => (u : Lp ℂ 2 μ) x
  let F (u : D) : E → ℂ := compareShapeVariation_manuscriptLiteralFourier (rep u)
  let h₁ (u : D) : Integrable (rep u) μ :=
    (manuscript_Lp2_mem_integrable_submodule_iff μ (u : Lp ℂ 2 μ)).mp u.property
  let h₂ (u : D) : MemLp (rep u) 2 μ := Lp.memLp (u : Lp ℂ 2 μ)
  let h (u : D) : MemLp (F u) 2 μ := hF (rep u) (h₁ u) (h₂ u)
  let toLp (u : D) : Lp ℂ 2 μ := (h u).toLp (F u)
  have hrep (u : D) : toLp u =ᵐ[μ] F u := (h u).coeFn_toLp
  refine { toFun := toLp, map_add' := ?_, map_smul' := ?_ }
  · intro u v
    have hab : rep (u+v) =ᵐ[μ] (fun x => rep u x + rep v x) :=
      Lp.coeFn_add (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    have hcong := manuscript_literalFourier_congr_ae _ _ hab
    apply Lp.ext
    filter_upwards [hrep (u+v), hrep u, hrep v, Lp.coeFn_add (toLp u) (toLp v)]
      with x hx hu hv ha
    change toLp (u+v) x = (toLp u + toLp v) x
    change (toLp u + toLp v) x = toLp u x + toLp v x at ha
    rw [hx, ha, hu, hv]
    change compareShapeVariation_manuscriptLiteralFourier (rep (u+v)) x = F u x + F v x
    rw [hcong]
    simpa only [F, one_mul] using
      literalFourier_add_const_mul (rep u) (rep v) (h₁ u) (h₁ v) (1 : ℂ) x
  · intro c u
    have hab : rep (c • u) =ᵐ[μ] (fun x => c * rep u x) := Lp.coeFn_smul c (u : Lp ℂ 2 μ)
    have hcong := manuscript_literalFourier_congr_ae _ _ hab
    apply Lp.ext
    filter_upwards [hrep (c • u), hrep u, Lp.coeFn_smul c (toLp u)] with x hx hu ha
    change toLp (c • u) x = (c • toLp u) x
    change (c • toLp u) x = c * toLp u x at ha
    rw [hx, ha, hu]
    change compareShapeVariation_manuscriptLiteralFourier (rep (c • u)) x = c * F u x
    rw [hcong]
    simpa only [F, Pi.zero_apply, zero_add, manuscript_literalFourier_zero_fun] using
      literalFourier_add_const_mul (0 : E → ℂ) (rep u) (integrable_zero E ℂ μ) (h₁ u) c x

public theorem manuscript_literalFourier_dense_linear_map_rep
    (d : ℕ)
    (hF : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, Integrable f → MemLp f 2 volume →
      MemLp (compareShapeVariation_manuscriptLiteralFourier f) 2 volume)
    (u : manuscript_Lp2_integrable_submodule
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    manuscript_literalFourier_dense_linear_map d hF u =ᵐ[volume]
      compareShapeVariation_manuscriptLiteralFourier (fun x => (u : Lp ℂ 2 volume) x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let v : Lp ℂ 2 μ := u
  let g : E → ℂ := fun x => v x
  have h₁ : Integrable g μ :=
    (manuscript_Lp2_mem_integrable_submodule_iff μ v).mp u.property
  have h₂ : MemLp g 2 μ := Lp.memLp v
  exact (hF g h₁ h₂).coeFn_toLp

end TuranConvex
