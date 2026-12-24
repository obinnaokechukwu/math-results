module
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_forward_isometry_surjective_from_projector_and_test_zero
    (d : ℕ)
    (hTestZero : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ, MemLp f 2 volume →
      (∀ g : EuclideanSpace ℝ (Fin d) → ℂ, Integrable g → MemLp g 2 volume →
        (∫ y, f y * conj (compareShapeVariation_manuscriptLiteralFourier g y)) = 0) →
      f =ᵐ[volume] 0)
    (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hProj : ∀ z, ∃ v ∈ T.toLinearMap.range, ∀ g ∈ T.toLinearMap.range,
      (∫ x, (z-v) x * conj (g x)) = 0)
    (c : ℂ) (hc : c ≠ 0)
    (hrep : ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, ∀ _hg₁ : Integrable g,
      ∀ hg₂ : MemLp g 2 volume, T (hg₂.toLp g) =ᵐ[volume]
        (fun x => c * compareShapeVariation_manuscriptLiteralFourier g x)) :
    Function.Surjective T := by
  let E := EuclideanSpace ℝ (Fin d)
  let L := Lp ℂ 2 (volume : Measure E)
  let R : Submodule ℂ L := T.toLinearMap.range
  intro z
  obtain ⟨v, hv, hvOrth⟩ := hProj z
  let f : L := z - v
  have hc' : conj c ≠ 0 := fun hz => hc (by simpa using congrArg (starRingEnd ℂ) hz)
  have hf_orth : ∀ g : E → ℂ, Integrable g → MemLp g 2 volume →
      (∫ y, f y * conj (compareShapeVariation_manuscriptLiteralFourier g y)) = 0 := by
    intro g hg₁ hg₂
    let U := T (hg₂.toLp g)
    have hU : U ∈ R := ⟨hg₂.toLp g, rfl⟩
    have hz : (∫ x, f x * conj (U x)) = 0 := hvOrth U hU
    have he : (∫ x, f x * conj (U x)) =
        conj c * ∫ x, f x * conj (compareShapeVariation_manuscriptLiteralFourier g x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hrep g hg₁ hg₂] with x hx
      change U x = c * compareShapeVariation_manuscriptLiteralFourier g x at hx
      rw [hx, map_mul]
      ac_rfl
    exact (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hc'
  have hf : (fun x : E => f x) =ᵐ[volume] 0 :=
    hTestZero (fun x : E => f x) (Lp.memLp f) hf_orth
  have hzero : f = 0 := Lp.ext (hf.trans (Lp.coeFn_zero ℂ 2 (volume : Measure E)).symm)
  have hzv : z = v := sub_eq_zero.mp hzero
  rw [hzv]
  exact hv

end TuranConvex
