module
public import TuranConvex.Interface
public import TuranConvex.PolarCoordinates
public import TuranConvex.PolarDefect

import all TuranConvex.Interface
import TuranConvex.ReciprocalNormalization
import TuranConvex.ActualWeightedPolar
import TuranConvex.RealCorrection
import TuranConvex.BodyAutocorrelation
import TuranConvex.PolarBallMoments

public section
open MeasureTheory
open scoped Pointwise ComplexOrder ENNReal
namespace TuranConvex

/-- The manuscript's actual two-sided polar-volume theorem: the genuine
Turán supremum is at least the body volume and at most the polar correction. -/
theorem turan_polar_volume_bounds {d : ℕ} (hd : 0 < d) (K : SymmetricBody d) :
    let S := (K.val : Set (Ambient d))
    let T := turanConstant ((2 : ℝ) • S)
    let b := polarUnitBallVolume d
    (volume S).toReal ≤ T ∧
      T ≤ b^2 / (((volume : Measure (Ambient d)).real (euclideanPolarBody K)) * (1 + polarDelta K)) := by
  let S := (K.val : Set (Ambient d))
  let U := (2:ℝ) • S
  let T := turanConstant U
  let b := polarUnitBallVolume d
  let V := (volume : Measure (Ambient d)).real (euclideanPolarBody K)
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  let δ := polarDelta K
  let C := (V/b^2)*(1+δ)
  let τ := 2*Real.pi
  change (volume S).toReal ≤ T ∧ T ≤ b^2/(V*(1+δ))
  have hK : IsCompact U := K.val.isCompact.smul (2:ℝ)
  have hb : 0<b := (probHaar_normalizations hd).1
  have hτ : 0<τ := by unfold τ; positivity
  have hδ : 0≤δ := polarDelta_nonneg hd K
  have hω : 0<ω.real Set.univ := polarBodyRayWeight_mass_pos hd K
  have hPolar := integral_polarRayWeight_one_eq_polarVolume_div hd K
  change (volume : Measure (Ambient d)) (euclideanPolarBody K) ≠ ∞ ∧
    Integrable (fun _ : polarUnitSphere d ↦ (1:ℝ)) ω ∧
    (∫ _ : polarUnitSphere d, (1:ℝ) ∂ω) = V/b at hPolar
  obtain ⟨_,hOne,hPolarV⟩ := hPolar
  have hOne_eq : (∫ _ : polarUnitSphere d, (1:ℝ) ∂ω) = ω.real Set.univ := by
    rw [integral_const, smul_eq_mul, mul_one]
  have hV : ω.real Set.univ=V/b := hOne_eq.symm.trans hPolarV
  have hVp : 0<V := by
    rw [hV] at hω
    exact (div_pos_iff_of_pos_right hb).1 hω
  have hDpos : 0<V*(1+δ) := mul_pos hVp (by linarith)
  have hRec := dualNormalizedObjectiveValues_body_inf K
  change (DualNormalizedObjectiveValues U).Nonempty ∧ 0<T ∧
    sInf (DualNormalizedObjectiveValues U)=T⁻¹ at hRec
  obtain ⟨hne,hTp,hInf⟩ := hRec
  have hEvery : ∀ r ∈ DualNormalizedObjectiveValues U, C ≤ r := by
    intro r hr
    obtain ⟨f,hf,rfl⟩ := hr
    have hDualMass := (dualNormalizedPhysicalTest_spectral_mass hK hf).1
    obtain ⟨hfc,hfS,hImag,_,hFn,hF0⟩ := hf
    let rf := fun x : Ambient d ↦ (f x).re
    let Fc := angularFourier f
    let F := fun ξ : Ambient d ↦ (Fc ξ).re
    have hRf : Continuous rf := Complex.continuous_re.comp hfc
    have hfcpt : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hfS
    have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfcpt
    have hRfi : Integrable rf := Complex.reCLM.integrable_comp hfi
    have hRcast : (fun x : Ambient d ↦ (rf x:ℂ))=f := by
      funext x
      apply Complex.ext <;> simp [rf,hImag x]
    have hRts : tsupport rf=tsupport f := by
      apply congrArg closure
      ext x
      change rf x≠0 ↔ f x≠0
      constructor
      · intro hx hfz
        exact hx (by simp [rf,hfz])
      · intro hx hrz
        apply hx
        exact (congrFun hRcast x).symm.trans (by simp [hrz])
    have hRsup : tsupport rf⊆U := hRts.symm ▸ hfS
    have hFint : Integrable F := Complex.reCLM.integrable_comp hDualMass
    have hstarf : (fun x ↦ star (f x))=f := by
      funext x
      apply Complex.ext <;> simp [hImag x]
    have hsF (ξ : Ambient d) : star (Fc ξ)=Fc ξ := by
      have hFz : (Fc ξ).im=0 := (Complex.nonneg_iff.mp (hFn ξ)).2.symm
      apply Complex.ext <;> simp [hFz]
    have hEven : Function.Even Fc := by
      intro ξ
      have H := angularFourier_star f ξ
      rw [hstarf] at H
      change Fc ξ = star (Fc (-ξ)) at H
      rw [hsF] at H
      exact H.symm
    have hWeighted := angular_polar_weighted_penalty_le_mass hd K rf hRf hRfi hRsup
      (by rw [hRcast];exact hFn)
      (by rw [hRcast];exact hF0)
      (by rw [hRcast];exact hEven)
      (by rw [hRcast];exact hFint)
    rw [hRcast] at hWeighted
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
      ((d:ℝ)+2)/2*(∫ x : Ambient d, x i*x j*rf x)
    let p := fun θ : polarUnitSphere d ↦
      polarPenalty d (polarQuadratic A (θ : Ambient d)/(h θ)^2-1)
    change A.transpose=A ∧ Integrable p ω ∧
      (∫ θ : polarUnitSphere d, 1+p θ ∂ω) ≤ (b/τ^d)*(∫ ξ : Ambient d, F ξ) at hWeighted
    obtain ⟨hA,hpi,hCost⟩ := hWeighted
    have hA' : A.IsSymm := hA
    have hOrd := polarDelta_le_objective hd K hA'
    change δ ≤ (∫ θ : polarUnitSphere d, p θ ∂ω)/ω.real Set.univ at hOrd
    have hOrd' := (le_div_iff₀ hω).1 hOrd
    rw [integral_add hOne hpi,hOne_eq] at hCost
    have hGain : (V/b)*(1+δ) ≤ (b/τ^d)*(∫ ξ : Ambient d, F ξ) := by
      rw [← hV]
      calc
        ω.real Set.univ*(1+δ) = ω.real Set.univ+δ*ω.real Set.univ := by ring
        _ ≤ ω.real Set.univ+(∫ θ : polarUnitSphere d, p θ ∂ω) :=
          add_le_add le_rfl hOrd'
        _ ≤ _ := hCost
    change C ≤ (τ^d)⁻¹*(∫ ξ : Ambient d, F ξ)
    calc
      C = ((V/b)*(1+δ))/b := by unfold C;field_simp
      _ ≤ ((b/τ^d)*(∫ ξ : Ambient d, F ξ))/b := div_le_div_of_nonneg_right hGain hb.le
      _ = _ := by rw [inv_eq_one_div];field_simp
  have hLower := le_csInf hne hEvery
  rw [hInf] at hLower
  have H := mul_le_mul_of_nonneg_right hLower hTp.le
  rw [inv_mul_cancel₀ hTp.ne'] at H
  refine ⟨(turanConstant_volume_bounds K).1, (le_div_iff₀ hDpos).2 ?_⟩
  calc
    T*(V*(1+δ)) = (C*T)*b^2 := by unfold C;field_simp
    _ ≤ 1*b^2 := mul_le_mul_of_nonneg_right H (sq_nonneg _)
    _ = _ := one_mul _
end TuranConvex
