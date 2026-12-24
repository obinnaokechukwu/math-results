module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualOriginalBodyGaugeRadialProfile
import TuranConvex.ManuscriptActualBodyNormalizedEvenMomentRadial
import TuranConvex.ManuscriptActualDirectionalMomentSlope
import TuranConvex.ManuscriptNormalizedMomentRatioFirstOrder
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace TuranConvex

/-- First-order linearization of the same body's literal normalized even
directional moment. The geometric input is only the actual first-order
gauge-radius and support-function path; the moment limit is not assumed.
The same statement permits a punctured sequence filter. -/
public theorem manuscript_actual_normalized_even_moment_slope
    (d j : ℕ) (l : Filter ℝ)
    (hs₀ : Tendsto (fun s : ℝ => s) l (𝓝 (0 : ℝ)))
    (hsne : ∀ᶠ s : ℝ in l, s ≠ 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    ∀ (X : ℝ → Set E) (Fᵣ Fₕ : ℝ → S → ℝ) (g : S → ℝ), Continuous g →
      ∀ (B : ℝ) (αᵣ αₕ : ℝ → ℝ), Tendsto αᵣ l (𝓝 0) → Tendsto αₕ l (𝓝 0) →
      let R := fun (s : ℝ) (θ : S) => (gauge (X s) (θ : E))⁻¹
      let h := fun (s : ℝ) (θ : S) => sSup ((fun y => inner ℝ (θ : E) y) '' (X s))
      (∀ᶠ s in l, IsCompact (X s) ∧ Convex ℝ (X s) ∧
        (∀ x ∈ X s, -x ∈ X s) ∧ (interior (X s)).Nonempty ∧
        (∀ θ, R s θ = 1+s*Fᵣ s θ) ∧ (∀ θ, h s θ = 1+s*Fₕ s θ) ∧
        (∀ θ, |Fᵣ s θ| ≤ B) ∧ (∀ θ, |Fₕ s θ| ≤ B) ∧
        (∀ θ, |Fᵣ s θ-g θ| ≤ αᵣ s) ∧ (∀ θ, |Fₕ s θ-g θ| ≤ αₕ s) ∧ B*|s| ≤ 1) →
      ∀ v : S,
      let n := 2*j
      let W := fun θ : S => (inner ℝ (v : E) (θ : E))^n
      let base : ℝ := ((d+1 : ℝ)/(d+1+n : ℝ)) * (∫ θ, W θ ∂σ)
      let M := fun s => (∫ x in X s, (inner ℝ (v : E) x)^n ∂μ) /
        (μ.real (X s)*(h s v)^n)
      Tendsto (fun s => (M s-base)/s) l
        (𝓝 ((d+1 : ℝ)*(∫ θ, W θ*g θ ∂σ) -
          base*((d+1 : ℝ)*(∫ θ, g θ ∂σ)+(n : ℝ)*g v))) := by
  intro E μ ν σ S X Fᵣ Fₕ g hg B αᵣ αₕ haᵣ haₕ R h hX v n W base M
  let D := d+1
  let m := D+n
  let scale : ℝ := (D : ℝ)/(m : ℝ)
  let J := fun s => ∫ θ : S, W θ*(R s θ)^m ∂σ
  let J₀ : ℝ := ∫ θ : S, W θ ∂σ
  let Jg : ℝ := ∫ θ : S, W θ*g θ ∂σ
  let N := fun s => scale * J s
  let A := fun s => ∫ θ : S, (R s θ)^D ∂σ
  let H := fun s => (h s v)^n
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hσ1 : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]
  have hConst (x : ℝ) : (∫ _ : S, x ∂σ) = x := by
    calc
      _ = σ.real univ • x := MeasureTheory.integral_const (μ := σ) x
      _ = _ := by rw [measureReal_def,hσ1,ENNReal.toReal_one,one_smul]
  have hRData : ∀ᶠ s in l, Continuous (R s) ∧
      (∀ θ, R s θ = 1+s*Fᵣ s θ) ∧ (∀ θ, |Fᵣ s θ| ≤ B) ∧
      (∀ θ, |Fᵣ s θ-g θ| ≤ αᵣ s) ∧ B*|s| ≤ 1 := by
    filter_upwards [hX] with s hs
    obtain ⟨hc,hconv,hsym,hi,hr,_,hf,_,ha,_,hsmall⟩ := hs
    have hrc : Continuous (R s) :=
      (manuscript_actual_original_body_gauge_radial_profile (X s) hc hconv hsym hi).2.1
    exact ⟨hrc,hr,hf,ha,hsmall⟩
  have hJ : Tendsto (fun s => (J s-J₀)/s) l (𝓝 ((m : ℝ)*Jg)) :=
    manuscript_actual_directional_moment_slope d m n l hs₀ hsne R Fᵣ g hg B αᵣ haᵣ hRData v
  have hScale : scale = (d+1 : ℝ)/(d+1+n : ℝ) := by
    simp only [scale,m,D,Nat.cast_add,Nat.cast_one]
  have hScaleBase : scale*J₀ = base := congrArg (· * J₀) hScale
  have hScaleDim : scale*(m : ℝ) = (D : ℝ) := by
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by dsimp only [m,D]; omega))
  have hN : Tendsto (fun s => (N s-base)/s) l (𝓝 ((D : ℝ)*Jg)) := by
    have hC : Tendsto (fun s => scale*((J s-J₀)/s)) l (𝓝 (scale*((m : ℝ)*Jg))) :=
      Filter.Tendsto.const_mul scale hJ
    have he : (fun s => scale*((J s-J₀)/s)) =
        fun s => (N s-base)/s := by
      funext s
      change scale*((J s-J₀)/s) = (scale*J s-base)/s
      rw [← hScaleBase,← mul_div_assoc,mul_sub]
    rw [he,← mul_assoc,hScaleDim] at hC
    exact hC
  have hA : Tendsto (fun s => (A s-1)/s) l (𝓝 ((D : ℝ)*(∫ θ : S, g θ ∂σ))) := by
    have hA₁ : Tendsto (fun s => ((∫ θ : S, (inner ℝ (v : E) (θ : E))^0 *
          (R s θ)^D ∂σ) - (∫ θ : S, (inner ℝ (v : E) (θ : E))^0 ∂σ))/s) l
        (𝓝 ((D : ℝ)*(∫ θ : S, (inner ℝ (v : E) (θ : E))^0*g θ ∂σ))) :=
      manuscript_actual_directional_moment_slope d D 0 l hs₀ hsne
        R Fᵣ g hg B αᵣ haᵣ hRData v
    simp only [pow_zero,one_mul] at hA₁
    have hA₂ : Tendsto (fun s => (A s-(∫ _ : S, (1 : ℝ) ∂σ))/s) l
        (𝓝 ((D : ℝ)*(∫ θ : S, g θ ∂σ))) := hA₁
    rwa [hConst (1 : ℝ)] at hA₂
  let Hv := fun (s : ℝ) (_ : S) => h s v
  let Fv := fun (s : ℝ) (_ : S) => Fₕ s v
  let gv := fun _ : S => g v
  have hHData : ∀ᶠ s in l, Continuous (Hv s) ∧
      (∀ θ, Hv s θ = 1+s*Fv s θ) ∧ (∀ θ, |Fv s θ| ≤ B) ∧
      (∀ θ, |Fv s θ-gv θ| ≤ αₕ s) ∧ B*|s| ≤ 1 := by
    filter_upwards [hX] with s hs
    obtain ⟨_,_,_,_,_,hh,_,hf,_,ha,hsmall⟩ := hs
    exact ⟨continuous_const,fun _ => hh v,fun _ => hf v,fun _ => ha v,hsmall⟩
  have hH : Tendsto (fun s => (H s-1)/s) l (𝓝 ((n : ℝ)*g v)) := by
    have hH₁ : Tendsto (fun s => ((∫ θ : S, (inner ℝ (v : E) (θ : E))^0 *
          (Hv s θ)^n ∂σ) - (∫ θ : S, (inner ℝ (v : E) (θ : E))^0 ∂σ))/s) l
        (𝓝 ((n : ℝ)*(∫ θ : S, (inner ℝ (v : E) (θ : E))^0*gv θ ∂σ))) :=
      manuscript_actual_directional_moment_slope d n 0 l hs₀ hsne
        Hv Fv gv continuous_const B αₕ haₕ hHData v
    simp only [pow_zero,one_mul] at hH₁
    have hH₂ : Tendsto (fun s => ((∫ _ : S, H s ∂σ) - (∫ _ : S, (1 : ℝ) ∂σ))/s) l
        (𝓝 ((n : ℝ)*(∫ _ : S, g v ∂σ))) := hH₁
    have hAlg : (fun s => ((∫ _ : S, H s ∂σ) - (∫ _ : S, (1 : ℝ) ∂σ))/s) =
        (fun s => (H s-1)/s) := by
      funext s
      rw [hConst (H s),hConst (1 : ℝ)]
    rwa [hAlg,hConst (g v)] at hH₂
  have hExact : M =ᶠ[l] fun s => N s/(A s*H s) := by
    filter_upwards [hX] with s hs
    obtain ⟨hc,hconv,hsym,hi,_,_,_,_,_,_,_⟩ := hs
    have hv :
        (∫ x in X s, (inner ℝ (v : E) x)^(2*j) ∂μ) / (μ.real (X s)*(h s v)^(2*j)) =
          ((d+1 : ℝ)/(d+1+(2*j : ℕ) : ℝ) *
            (∫ θ : S, (R s θ)^(d+1+2*j) * (inner ℝ (v : E) (θ : E))^(2*j) ∂σ)) /
          ((∫ θ : S, (R s θ)^(d+1) ∂σ)*(h s v)^(2*j)) :=
      manuscript_actual_body_normalized_even_moment_radial (X s) hc hconv hsym hi v j
    have hComm :
        (∫ θ : S, (R s θ)^(d+1+2*j) * (inner ℝ (v : E) (θ : E))^(2*j) ∂σ) = J s := by
      apply integral_congr_ae
      exact ae_of_all σ fun θ => by
        change (R s θ)^(d+1+2*j) * (inner ℝ (v : E) (θ : E))^(2*j) =
          (inner ℝ (v : E) (θ : E))^(2*j) * (R s θ)^(d+1+2*j)
        exact mul_comm _ _
    have hDen :
        ((∫ θ : S, (R s θ)^(d+1) ∂σ)*(h s v)^(2*j)) = A s * H s := rfl
    rw [hComm,hDen] at hv
    exact hv.trans (congrArg (fun z : ℝ => z * J s / (A s * H s)) hScale.symm)
  have hResult := manuscript_normalized_moment_ratio_first_order l hs₀ hsne
    N A H base ((D : ℝ)*Jg) ((D : ℝ)*(∫ θ : S, g θ ∂σ)) ((n : ℝ)*g v) hN hA hH
  have hEq : (fun s => (N s/(A s*H s)-base)/s) =ᶠ[l] fun s => (M s-base)/s := by
    filter_upwards [hExact] with s hs
    rw [hs]
  have hOut := hResult.congr' hEq
  have hDreal : (D : ℝ) = (d+1 : ℝ) := by
    simp only [D,Nat.cast_add,Nat.cast_one]
  rw [hDreal] at hOut
  exact hOut

end TuranConvex
