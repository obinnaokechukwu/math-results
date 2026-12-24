module
public import TuranConvex.ActualEvenSpanSupportedPolynomialRepresentation
public import TuranConvex.ActualSphereContinuousIntegralProductBilinear
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace TuranConvex

/-- The constant mode is removed exactly from the true Haar covariance.
This independent actual sphere lemma uses the genuine finite even
filtration: its zeroth span is constant and every positive orthogonal
stratum has mean zero. -/
public theorem manuscript_actual_geometric_covariance_strata
    (d r : ℕ)
    (s : ℕ→Finset C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (hmem : ∀ n,∀ v∈s n,∃ a:Fin (d+1)→ℕ,
      (∑ i,a i)≤2*n ∧ Even (∑ i,a i) ∧ v=actual_sphere_monomial_map (d+1) a)
    (hcover : ∀ n,∀ a:Fin (d+1)→ℕ,(∑ i,a i)≤2*n→Even (∑ i,a i)→
      actual_sphere_monomial_map (d+1) a∈s n)
    (hMono : Monotone (fun n=>Submodule.span ℝ (↑(s n):Set
      C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))))
    (f : C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (p : ℕ→C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (hp : ∀ m,p m∈Submodule.span ℝ (↑(s m):Set C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ)))
    (hSum : (∑ m∈Finset.range (r+1),p m)=f)
    (hOrth : let E := EuclideanSpace ℝ (Fin (d+1))
      let S := sphere (0:E) 1
      let μ : Measure E := volume
      let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
      ∀ m v, v∈Submodule.span ℝ (↑(s m):Set C(S,ℝ))→
        (∫ θ:S,p (m+1) θ*v θ ∂σ)=0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    ∀ g:C(S,ℝ), (∫ θ:S,f θ*g θ ∂σ)-(∫ θ:S,f θ ∂σ)*(∫ θ:S,g θ ∂σ)=
      ∑ m∈Finset.range (r+1),(if m=0 then 0 else 1)*(∫ θ:S,p m θ*g θ ∂σ) := by
  classical
  intro E S μ σ g
  let ν := μ.toSphere
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  obtain ⟨B,hB,_hSym,_hPos⟩ := actual_sphere_continuous_integral_product_bilinear (d+1) (Nat.succ_pos d)
  let V := fun n=>Submodule.span ℝ (↑(s n):Set C(S,ℝ))
  obtain ⟨P₀,hP₀,_hPar,hPval⟩ :=
    actual_even_span_supported_polynomial_representation (d+1) 0 s hmem (p 0) (hp 0)
  let a₀ := P₀.coeff 0
  have hConst (θ:S) : p 0 θ=a₀ := by
    have hz : P₀.totalDegree=0 := Nat.eq_zero_of_le_zero (by simpa using hP₀)
    have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hz
    rw [hPval θ,hC,MvPolynomial.eval_C]
  have hOne : (1:C(S,ℝ))∈V 0 := by
    have h := hcover 0 (fun _=>0) (by simp) (by simp)
    have he : actual_sphere_monomial_map (d+1) (fun _=>0)=(1:C(S,ℝ)) := by
      ext θ
      change (∏ i:Fin (d+1),(θ.val i)^((fun _=>0) i))=1
      simp
    rw [he] at h
    exact Submodule.subset_span h
  have hMean (m:ℕ) (hm:m≠0) : B (p m) 1=0 := by
    cases m with
    | zero => exact (hm rfl).elim
    | succ m =>
      rw [hB]
      exact hOrth m 1 (hMono (Nat.zero_le m) hOne)
  have hB0 (g:C(S,ℝ)) : B (p 0) g=a₀*(∫ θ:S,g θ ∂σ) := by
    rw [hB]
    change (∫ θ:S,p 0 θ*g θ ∂σ)=_
    simp_rw [hConst]
    exact integral_const_mul _ _
  have hMeanB : B f 1=a₀ := by
    rw [←hSum,map_sum,LinearMap.sum_apply]
    rw [Finset.sum_eq_single 0]
    · rw [hB0]
      simp only [one_apply]
      have hOneInt : (∫ _θ:S,(1:ℝ) ∂σ)=1 := by
        rw [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
      rw [hOneInt,mul_one]
    · intro m _ hm
      exact hMean m hm
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.succ_pos r))).elim
  have hMeanF : (∫ θ:S,f θ ∂σ)=a₀ := by
    rw [hB] at hMeanB
    simpa only [one_apply,mul_one] using hMeanB
  have hCorr : (∫ θ:S,f θ*g θ ∂σ)=∑ m∈Finset.range (r+1),∫ θ:S,p m θ*g θ ∂σ := by
    rw [←hB,←hSum,map_sum,LinearMap.sum_apply]
    simp_rw [hB]
    rfl
  have hCorr0 : (∫ θ:S,p 0 θ*g θ ∂σ)=a₀*(∫ θ:S,g θ ∂σ) := by
    rw [←hB,hB0]
  rw [hCorr,hMeanF,←hCorr0]
  let R := Finset.range (r+1)
  let H := fun m:ℕ=>∫ θ:S,p m θ*g θ ∂σ
  have h0R : 0∈R := Finset.mem_range.mpr (Nat.succ_pos r)
  have h₁ : (∑ m∈R,H m)-H 0=∑ m∈R.erase 0,H m := by
    rw [← Finset.sum_erase_add R H h0R,add_sub_cancel_right]
  have h₂ : (∑ m∈R,(if m=0 then 0 else 1)*H m)=∑ m∈R.erase 0,H m := by
    have hZ : (if (0:ℕ)=0 then (0:ℝ) else 1)*H 0=0 := by
      rw [ite_eq_left rfl,zero_mul]
    have hh := Finset.sum_erase_add R (fun m=>(if m=0 then (0:ℝ) else 1)*H m) h0R
    change (∑ m∈R.erase 0,(if m=0 then 0 else 1)*H m)+
      (if (0:ℕ)=0 then (0:ℝ) else 1)*H 0=(∑ m∈R,(if m=0 then 0 else 1)*H m) at hh
    rw [hZ,add_zero] at hh
    rw [←hh]
    apply Finset.sum_congr rfl
    intro m hm
    rw [ite_eq_right (Finset.ne_of_mem_erase hm),one_mul]
  exact h₁.trans h₂.symm

end TuranConvex
