module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalBodyGaugeRadialProfile
import TuranConvex.ManuscriptActualBodyNormalizedEvenMomentRadial
import TuranConvex.ManuscriptActualDirectionalMomentUniformFirstOrder
import TuranConvex.CompareShapeVariationSupportPowerFirstOrder
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- Uniform dominating bound for the actual compact body's normalized even
moment difference quotient near the ball. All geometric inputs are actual
gauge-radius and support fields; the quotient bound is proved here. -/
public theorem manuscript_actual_normalized_even_moment_quotient_bound
    (d j : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let D := d+1
    let n := 2*j
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (X : Set E), IsCompact X → Convex ℝ X → (∀ x ∈ X, -x ∈ X) →
        (interior X).Nonempty →
        ∀ (s B : ℝ), s ≠ 0 → 0 ≤ B → B*|s| ≤ 1/2 →
        ∀ (Fᵣ Fₕ : S → ℝ),
        let R : S → ℝ := fun θ => (gauge X (θ : E))⁻¹
        let h : S → ℝ := fun θ => sSup ((fun y => inner ℝ (θ : E) y) '' X)
        (∀ θ, R θ = 1+s*Fᵣ θ) → (∀ θ, h θ = 1+s*Fₕ θ) →
        (∀ θ, |Fᵣ θ| ≤ B) → (∀ θ, |Fₕ θ| ≤ B) →
        ∀ v : S,
        let W := fun θ : S => (inner ℝ (v : E) (θ : E))^n
        let M₀ := ((D : ℝ)/((D+n : ℕ) : ℝ)) * (∫ θ : S, W θ ∂σ)
        let M := (∫ x in X, (inner ℝ (v : E) x)^n ∂μ) / (μ.real X*(h v)^n)
        |(M-M₀)/s| ≤ K*B := by
  intro E μ ν σ S D n
  let m := D+n
  obtain ⟨Cₘ,hCₘ,hAngular⟩ := manuscript_actual_directional_moment_uniform_first_order d m n
  obtain ⟨CD,hCD,hVolume⟩ := manuscript_actual_directional_moment_uniform_first_order d D 0
  obtain ⟨Cₕ,hCₕ,hSupport⟩ := compareShapeVariation_supportPowerFirstOrder n
  let L : ℝ := (1/2)^m
  let C₁ : ℝ := Cₘ + (m : ℝ)
  let C₂ : ℝ := (CD + (D : ℝ)) + (2 : ℝ)^D*(Cₕ + (n : ℝ))
  let K := (C₁+C₂)/L
  have hL : 0 < L := pow_pos (by norm_num : (0 : ℝ) < 1/2) _
  have hC₁ : 0 ≤ C₁ := add_nonneg hCₘ (Nat.cast_nonneg _)
  have hC₂ : 0 ≤ C₂ :=
    add_nonneg (add_nonneg hCD (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg hCₕ (Nat.cast_nonneg _)))
  refine ⟨K,div_nonneg (add_nonneg hC₁ hC₂) hL.le,?_⟩
  intro X hX hConv hSym hI s B hs hB hsB Fᵣ Fₕ R h hR₁ hh₁ hFr hFh v W M₀ M
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hσ1 : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]
  let _ : IsProbabilityMeasure σ := ⟨hσ1⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have cint (f : S → ℝ) (hc : Continuous f) : Integrable f σ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hConst (x : ℝ) : (∫ _ : S, x ∂σ) = x := by
    calc
      _ = σ.real univ • x := MeasureTheory.integral_const (μ := σ) x
      _ = _ := by rw [measureReal_def,hσ1,ENNReal.toReal_one,one_smul]
  have hsmall : B*|s| ≤ 1 := hsB.trans (by norm_num)
  have hRcont : Continuous R :=
    (manuscript_actual_original_body_gauge_radial_profile X hX hConv hSym hI).2.1
  have hRange (z f : ℝ) (he : z = 1+s*f) (hf : |f| ≤ B) :
      (1/2 : ℝ) ≤ z ∧ z ≤ 2 := by
    have hProd : |s*f| ≤ 1/2 := by
      rw [abs_mul,mul_comm |s|]
      exact (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans hsB
    have hlo := (abs_le.mp hProd).1
    have hhi := (abs_le.mp hProd).2
    constructor <;> linarith only [he,hlo,hhi]
  have hR (θ : S) : (1/2 : ℝ) ≤ R θ ∧ R θ ≤ 2 := hRange _ _ (hR₁ θ) (hFr θ)
  have hh (θ : S) : (1/2 : ℝ) ≤ h θ ∧ h θ ≤ 2 := hRange _ _ (hh₁ θ) (hFh θ)
  have clean (C k : ℝ) (hC : 0 ≤ C) :
      (C*B^2*|s|+k*B)*|s| ≤ (C+k)*B*|s| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _ = C*B*(B*|s|)+k*B := by ring
      _ ≤ C*B*1+k*B := add_le_add
        (mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC hB)) le_rfl
      _ = _ := by ring
  let J := ∫ θ : S, W θ*(R θ)^m ∂σ
  let J₀ := ∫ θ : S, W θ ∂σ
  let A := ∫ θ : S, (R θ)^D ∂σ
  let H := (h v)^n
  let p : ℝ := (D : ℝ)/(m : ℝ)
  let N := p*J
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by dsimp only [m,D]; omega)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_le_one hm).mpr (Nat.cast_le.mpr (Nat.le_add_right D n))⟩
  have hJ : |J-J₀| ≤ C₁*B*|s| := by
    have hJraw : |J-J₀-((m : ℝ)*s)*(∫ θ : S, W θ*(0 : ℝ) ∂σ)| ≤
        (Cₘ*B^2*|s|+(m : ℝ)*B)*|s| :=
      hAngular v R Fᵣ (fun _ => 0) hRcont continuous_const s B B hR₁ hFr
        (fun θ => by simpa only [sub_zero] using hFr θ) hsmall
    have hJclose : |J-J₀-((m : ℝ)*s)*(∫ _ : S, (0 : ℝ) ∂σ)| ≤
        (Cₘ*B^2*|s|+(m : ℝ)*B)*|s| := by
      simpa only [mul_zero] using hJraw
    rw [hConst (0 : ℝ),mul_zero,sub_zero] at hJclose
    exact hJclose.trans (clean Cₘ (m : ℝ) hCₘ)
  have hA : |A-1| ≤ (CD+(D : ℝ))*B*|s| := by
    have hAraw : |(∫ θ : S, (inner ℝ (v : E) (θ : E))^0*(R θ)^D ∂σ) -
        (∫ θ : S, (inner ℝ (v : E) (θ : E))^0 ∂σ) -
        ((D : ℝ)*s)*(∫ θ : S, (inner ℝ (v : E) (θ : E))^0*(0 : ℝ) ∂σ)| ≤
        (CD*B^2*|s|+(D : ℝ)*B)*|s| :=
      hVolume v R Fᵣ (fun _ => 0) hRcont continuous_const s B B hR₁ hFr
        (fun θ => by simpa only [sub_zero] using hFr θ) hsmall
    simp only [pow_zero,one_mul,mul_zero] at hAraw
    have hb : |A-(∫ _ : S, (1 : ℝ) ∂σ)-((D : ℝ)*s)*(∫ _ : S, (0 : ℝ) ∂σ)| ≤
        (CD*B^2*|s|+(D : ℝ)*B)*|s| := hAraw
    rw [hConst (1 : ℝ),hConst (0 : ℝ),mul_zero,sub_zero] at hb
    exact hb.trans (clean CD (D : ℝ) hCD)
  have hH : |H-1| ≤ (Cₕ+(n : ℝ))*B*|s| := by
    have h := hSupport (h v) s (Fₕ v) 0 B B (hh₁ v) (hFh v)
      (by simpa only [sub_zero] using hFh v) hsmall
    have hs' : |H-1| ≤ (Cₕ*B^2*|s|+(n : ℝ)*B)*|s| := by
      simpa only [H,mul_zero,add_zero] using h
    exact hs'.trans (clean Cₕ (n : ℝ) hCₕ)
  have hAp : Integrable (fun θ : S => (R θ)^D) σ := cint _ (hRcont.pow _)
  have hAlo : (1/2 : ℝ)^D ≤ A := by
    have ha := integral_mono (integrable_const ((1/2 : ℝ)^D)) hAp
      (fun θ => pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (hR θ).1 _)
    rw [hConst ((1/2 : ℝ)^D)] at ha
    exact ha
  have hAhi : A ≤ (2 : ℝ)^D := by
    have ha := integral_mono hAp (integrable_const ((2 : ℝ)^D))
      (fun θ => pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1/2).trans (hR θ).1) (hR θ).2 _)
    rw [hConst ((2 : ℝ)^D)] at ha
    exact ha
  have hHlo : (1/2 : ℝ)^n ≤ H :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) (hh v).1 _
  have hApos : 0 < A := (pow_pos (by norm_num : (0 : ℝ) < 1/2) _).trans_le hAlo
  have hHpos : 0 < H := (pow_pos (by norm_num : (0 : ℝ) < 1/2) _).trans_le hHlo
  have hDen : L ≤ A*H := by
    change (1/2 : ℝ)^(D+n) ≤ A*H
    rw [pow_add]
    exact mul_le_mul hAlo hHlo (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) _) hApos.le
  have hWb (θ : S) : |W θ| ≤ 1 := by
    have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hb := abs_real_inner_le_norm (v : E) (θ : E)
    rw [hv,hθ,mul_one] at hb
    change |(inner ℝ (v : E) (θ : E))^n| ≤ 1
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hb
  have hWI : Integrable W σ := cint _ (((continuous_const : Continuous (fun _ : S => (v : E))).inner
      continuous_subtypeVal).pow n)
  have hJ₀ : |J₀| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    have hJ₀b := integral_mono hWI.abs (integrable_const (1 : ℝ)) hWb
    rwa [hConst (1 : ℝ)] at hJ₀b
  have hM₀ : |M₀| ≤ 1 := by
    change |p*J₀| ≤ 1
    rw [abs_mul,abs_of_nonneg hp.1]
    simpa only [one_mul] using mul_le_mul hp.2 hJ₀ (abs_nonneg _) zero_le_one
  have hN : |N-M₀| ≤ C₁*B*|s| := by
    change |p*J-p*J₀| ≤ C₁*B*|s|
    rw [← mul_sub,abs_mul,abs_of_nonneg hp.1]
    simpa only [one_mul] using mul_le_mul hp.2 hJ (abs_nonneg _) zero_le_one
  have hDenClose : |A*H-1| ≤ C₂*B*|s| := by
    calc
      _ = |(A-1)+A*(H-1)| := congrArg _ (by ring)
      _ ≤ |A-1|+|A*(H-1)| := abs_add_le _ _
      _ = |A-1|+A*|H-1| := by rw [abs_mul,abs_of_nonneg hApos.le]
      _ ≤ ((CD+(D : ℝ))*B*|s|)+(2 : ℝ)^D*((Cₕ+(n : ℝ))*B*|s|) :=
        add_le_add hA (mul_le_mul hAhi hH (abs_nonneg _) (pow_nonneg zero_le_two _))
      _ = _ := by dsimp only [C₂]; ring
  have hM :
      (∫ x in X, (inner ℝ (v : E) x)^(2*j) ∂μ) / (μ.real X*(h v)^(2*j)) =
        ((d+1 : ℝ)/(d+1+(2*j : ℕ) : ℝ) *
          (∫ θ : S, (R θ)^(d+1+2*j) * (inner ℝ (v : E) (θ : E))^(2*j) ∂σ)) /
          ((∫ θ : S, (R θ)^(d+1) ∂σ)*(h v)^(2*j)) :=
    manuscript_actual_body_normalized_even_moment_radial X hX hConv hSym hI v j
  have hp' : ((d+1 : ℝ)/(d+1+(2*j : ℕ) : ℝ)) = p := by
    simp only [p,m,D,n,Nat.cast_add,Nat.cast_one]
  have hComm : (∫ θ : S, (R θ)^m * W θ ∂σ) = J := by
    apply integral_congr_ae
    exact ae_of_all σ fun θ => mul_comm _ _
  have hMExact : M = N/(A*H) := by
    calc
      _ = ((d+1 : ℝ)/(d+1+(2*j : ℕ) : ℝ)*(∫ θ : S, (R θ)^m*W θ ∂σ))/(A*H) := hM
      _ = _ := by rw [hp',hComm]
  have hMeq : M-M₀ = ((N-M₀)-M₀*(A*H-1))/(A*H) := by
    rw [hMExact]
    field_simp [hApos.ne',hHpos.ne']
    ring
  have hRem : |(N-M₀)-M₀*(A*H-1)| ≤ (C₁+C₂)*B*|s| := by
    calc
      _ = |(N-M₀)+ -(M₀*(A*H-1))| := by rw [sub_eq_add_neg]
      _ ≤ |N-M₀|+|-(M₀*(A*H-1))| := abs_add_le _ _
      _ = |N-M₀| + |M₀| * |A*H-1| := by rw [abs_neg,abs_mul]
      _ ≤ C₁*B*|s|+1*(C₂*B*|s|) :=
          add_le_add hN (mul_le_mul hM₀ hDenClose (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  rw [hMeq,abs_div,abs_div,abs_of_pos (mul_pos hApos hHpos)]
  have hRem' : |(N-M₀)-M₀*(A*H-1)| / (A*H) ≤ K*B*|s| := by
    calc
      _ ≤ |(N-M₀)-M₀*(A*H-1)| / L :=
        div_le_div_of_nonneg_left (abs_nonneg _) hL hDen
      _ ≤ ((C₁+C₂)*B*|s|) / L := div_le_div_of_nonneg_right hRem hL.le
      _ = _ := by dsimp only [K]; ring
  exact (div_le_iff₀ (abs_pos.mpr hs)).2 hRem'

end TuranConvex
