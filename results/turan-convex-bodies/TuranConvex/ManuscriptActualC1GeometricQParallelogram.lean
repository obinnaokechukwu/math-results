module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal
namespace TuranConvex

/-- Literal geometric quadratic form of the manuscript's C¹
variation lemma, on the normalized true Haar sphere. -/
@[expose] public noncomputable def manuscript_actual_C1_geometric_Q
    (d : ℕ) (F : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (G : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1))) : ℝ :=
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
  let D : ℝ := (d+1:ℕ)
  D/2*(∫ θ, ‖G θ‖^2 ∂σ)-D^2*((∫ θ,(F θ)^2 ∂σ)-(∫ θ,F θ ∂σ)^2)

/-- The actual geometric quadratic form obeys the parallelogram
identity. This is the scalar polarization used to identify the mixed
spectral first variation, not an assumed Hilbert correspondence. -/
public theorem manuscript_actual_C1_geometric_Q_parallelogram
    (d : ℕ)
    (F H : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (G J : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (hF : Continuous F) (hH : Continuous H) (hG : Continuous G) (hJ : Continuous J) :
    manuscript_actual_C1_geometric_Q d (fun x => F x+H x) (fun x => G x+J x) +
    manuscript_actual_C1_geometric_Q d (fun x => F x-H x) (fun x => G x-J x) =
      2*manuscript_actual_C1_geometric_Q d F G+2*manuscript_actual_C1_geometric_Q d H J := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let D : ℝ := (d+1:ℕ)
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hI (f : S → ℝ) (hf : Continuous f) : Integrable f σ := by
    obtain ⟨Bf,hBf⟩ := (isCompact_range hf.norm).bddAbove
    exact Integrable.of_bound hf.measurable.aestronglyMeasurable Bf
      (ae_of_all _ fun x => hBf ⟨x,rfl⟩)
  have hFi := hI F hF
  have hHi := hI H hH
  have hFsum : (∫ x : S,(F x+H x)^2 ∂σ)+(∫ x : S,(F x-H x)^2 ∂σ) =
      2*(∫ x : S,(F x)^2 ∂σ)+2*(∫ x : S,(H x)^2 ∂σ) := by
    have hplus : Integrable (fun x : S => (F x+H x)^2) σ :=
      hI _ ((hF.add hH).pow 2)
    have hminus : Integrable (fun x : S => (F x-H x)^2) σ :=
      hI _ ((hF.sub hH).pow 2)
    have hF2 : Integrable (fun x : S => F x^2) σ := hI _ (hF.pow 2)
    have hH2 : Integrable (fun x : S => H x^2) σ := hI _ (hH.pow 2)
    rw [← integral_add hplus hminus, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hF2.const_mul 2) (hH2.const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hGsum : (∫ x : S,‖G x+J x‖^2 ∂σ)+(∫ x : S,‖G x-J x‖^2 ∂σ) =
      2*(∫ x : S,‖G x‖^2 ∂σ)+2*(∫ x : S,‖J x‖^2 ∂σ) := by
    have hplus : Integrable (fun x : S => ‖G x+J x‖^2) σ :=
      hI _ ((hG.add hJ).norm.pow 2)
    have hminus : Integrable (fun x : S => ‖G x-J x‖^2) σ :=
      hI _ ((hG.sub hJ).norm.pow 2)
    have hG2 : Integrable (fun x : S => ‖G x‖^2) σ := hI _ (hG.norm.pow 2)
    have hJ2 : Integrable (fun x : S => ‖J x‖^2) σ := hI _ (hJ.norm.pow 2)
    rw [← integral_add hplus hminus, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hG2.const_mul 2) (hJ2.const_mul 2)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ‖G x + J x‖ ^ 2 + ‖G x - J x‖ ^ 2 = 2 * ‖G x‖ ^ 2 + 2 * ‖J x‖ ^ 2
      rw [norm_add_sq_real,norm_sub_sq_real]
      ring
  let m := ∫ x : S,F x ∂σ
  let n := ∫ x : S,H x ∂σ
  have hMean₁ : (∫ x : S,F x+H x ∂σ) = m+n := integral_add hFi hHi
  have hMean₂ : (∫ x : S,F x-H x ∂σ) = m-n := integral_sub hFi hHi
  change D/2*(∫ x : S,‖G x+J x‖^2 ∂σ)-D^2*((∫ x : S,(F x+H x)^2 ∂σ)-
    (∫ x : S,F x+H x ∂σ)^2)+
    (D/2*(∫ x : S,‖G x-J x‖^2 ∂σ)-D^2*((∫ x : S,(F x-H x)^2 ∂σ)-
    (∫ x : S,F x-H x ∂σ)^2)) =
    2*(D/2*(∫ x : S,‖G x‖^2 ∂σ)-D^2*((∫ x : S,(F x)^2 ∂σ)-m^2))+
    2*(D/2*(∫ x : S,‖J x‖^2 ∂σ)-D^2*((∫ x : S,(H x)^2 ∂σ)-n^2))
  rw [hMean₁,hMean₂]
  calc
    _ = D/2*((∫ x : S,‖G x+J x‖^2 ∂σ)+(∫ x : S,‖G x-J x‖^2 ∂σ))-
        D^2*((∫ x : S,(F x+H x)^2 ∂σ)+(∫ x : S,(F x-H x)^2 ∂σ)-
          ((m+n)^2+(m-n)^2)) := by ring
    _ = _ := by rw [hFsum,hGsum]; ring

end TuranConvex
