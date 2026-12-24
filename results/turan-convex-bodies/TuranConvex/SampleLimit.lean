module
public import TuranConvex.Interface
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all TuranConvex.Interface
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open MeasureTheory Filter
open scoped Topology
namespace TuranConvex

private theorem line_mesh_riemann (F : ℝ → ℂ) (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (4*n), ((n:ℝ)⁻¹) • F (-2+(j:ℝ)/n))
      atTop (𝓝 (∫ x : ℝ in -2..2, F x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Set.Icc (-2:ℝ) 2) hF.continuousOn) (ε/8) (by positivity)
  have hinv : Tendsto (fun n : ℕ ↦ 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hinv.eventually_lt_const hδ] with n hn hstep
  have hnr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let p := fun j : ℕ ↦ -2+(j:ℝ)/n
  have p0 : p 0 = -2 := by simp [p]
  have pN : p (4*n) = 2 := by dsimp [p];push_cast;field_simp;norm_num
  have pd (j : ℕ) : p (j+1)-p j = 1/(n:ℝ) := by dsimp [p];push_cast;ring
  have hp (j : ℕ) (hj : j≤4*n) : p j ∈ Set.Icc (-2:ℝ) 2 := by
    have hr : (j:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp [p];linarith [div_nonneg (Nat.cast_nonneg j : 0≤(j:ℝ)) hnr.le],
      by dsimp [p];linarith [(div_le_iff₀ hnr).mpr (show (j:ℝ)≤4*n by linarith)]⟩
  have hb (j : ℕ) (hj : j<4*n) :
      ‖(n:ℝ)⁻¹ • F (p j) - ∫ x in p j..p (j+1), F x‖ ≤ (ε/8)*(1/(n:ℝ)) := by
    have hmono : p j ≤ p (j+1) := by linarith [pd j,one_div_pos.mpr hnr]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x ↦ F (p j)-F x) (a:=p j) (b:=p (j+1)) (C:=ε/8) (by
      intro x hx
      rw [Set.uIoc_of_le hmono] at hx
      have hx' : x ∈ Set.Icc (-2:ℝ) 2 := ⟨(hp j hj.le).1.trans hx.1.le,hx.2.trans (hp (j+1) hj).2⟩
      have hd : dist (p j) x < δ := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1.le)]; linarith [hx.2,pd j]
      simpa only [dist_eq_norm] using (hcont _ (hp j hj.le) _ hx' hd).le)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable ..),intervalIntegral.integral_const,pd,abs_of_pos (one_div_pos.mpr hnr),one_div] at hnorm
    simpa only [one_div] using hnorm
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a:=p) (n:=4*n) (fun _ _ ↦ hF.intervalIntegrable (μ:=volume) ..)
  rw [p0,pN] at hi
  rw [dist_eq_norm,←hi,←Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (4*n), (ε/8)*(1/(n:ℝ)) := Finset.sum_le_sum fun j hj ↦ hb j (Finset.mem_range.mp hj)
    _ = ε/2 := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];push_cast;field_simp;ring
    _ < ε := by linarith

/-- The actual angular transform of the half-supported step density, with the centering phase
and one common cell-average character. -/
theorem factorCellDensity_angular_integral (n : ℕ) (hn : 0<n) (a : Fin (2*n) → ℂ) (t : ℝ) :
    (∫ x : ℝ, factorCellDensity n a x * Complex.exp (-Complex.I * (t*x : ℝ))) =
      ((∫ y : ℝ in 0..1, Complex.exp (-Complex.I * (t*y/(n:ℝ) : ℝ))) *
        Complex.exp (Complex.I * (t:ℂ))) *
          ∑ j, a j * toeplitzPhase (t/(n:ℝ)) (-((j.val:ℕ):ℤ)) := by
  classical
  let k := fun x : ℝ ↦ Complex.exp (-Complex.I * (t*x : ℝ))
  let v := fun y : ℝ ↦ Complex.exp (-Complex.I * (t*y/(n:ℝ) : ℝ))
  let C : ℂ := ∫ y : ℝ in 0..1, v y
  let ψ := fun j : Fin (2*n) ↦ toeplitzPhase (t/(n:ℝ)) (-((j.val:ℕ):ℤ))
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hk : Continuous k := by dsimp [k];fun_prop
  have hfun (x : ℝ) : factorCellDensity n a x*k x =
      ∑ j, (factorCellInterval n j).indicator (fun x ↦ ((n:ℂ)*a j)*k x) x := by
    simp only [factorCellDensity,Finset.sum_mul]; apply Finset.sum_congr rfl
    intro j _;exact (Set.indicator_mul_left (factorCellInterval n j) (fun _ ↦ (n:ℂ)*a j) k).symm
  have hint (j : Fin (2*n)) : Integrable ((factorCellInterval n j).indicator (fun x ↦ ((n:ℂ)*a j)*k x)) := by
    rw [factorCellInterval,integrable_indicator_iff measurableSet_Ioc]
    exact (continuous_const.mul hk).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  change (∫ x, factorCellDensity n a x*k x) = (C*Complex.exp (Complex.I*(t:ℂ)))*∑ j, a j*ψ j
  simp_rw [hfun]; rw [integral_finsetSum _ (fun j _ ↦ hint j), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [factorCellInterval,integral_indicator measurableSet_Ioc]
  let l := -1+(j.val:ℝ)/n
  let r := -1+((j.val:ℝ)+1)/n
  have hr : r=1/(n:ℝ)+l := by dsimp [r,l];ring
  have hlr : l≤r := by rw [hr];linarith [one_div_pos.mpr hnr]
  change (∫ x in Set.Ioc l r, ((n:ℂ)*a j)*k x) = _
  rw [←intervalIntegral.integral_of_le hlr,intervalIntegral.integral_const_mul]
  have haff := intervalIntegral.integral_comp_div_add (a:=0) (b:=1) k hnr.ne' l
  rw [zero_div,zero_add,←hr,Complex.real_smul,Complex.ofReal_natCast] at haff
  have hphase (y : ℝ) : k (y/n+l) = (Complex.exp (Complex.I*(t:ℂ))*ψ j)*v y := by
    dsimp [k,ψ,v,l,toeplitzPhase]
    rw [←Complex.exp_add,←Complex.exp_add]; push_cast; congr 1; ring
  simp_rw [hphase] at haff
  rw [intervalIntegral.integral_const_mul] at haff
  change (_*C) = _ at haff
  calc
    _ = a j*((n:ℂ)*∫ x in l..r,k x) := by ring
    _ = _ := by rw [←haff];ring

/-- The shared cell multiplier tends to one at each fixed real frequency. -/
theorem line_cell_average_tendsto_one (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ in 0..1, Complex.exp (-Complex.I * (t*y/(n:ℝ) : ℝ)))
      atTop (𝓝 (1:ℂ)) := by
  let F := fun (n : ℕ) (y : ℝ) ↦ Complex.exp (-Complex.I * (t*y/(n:ℝ) : ℝ))
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (a:=0) (b:=1) (l:=atTop) (F:=F) (f:=fun _ ↦ (1:ℂ)) (fun _ ↦ (1:ℝ))
    (Eventually.of_forall fun n ↦ (show Continuous (F n) by dsimp [F];fun_prop).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x _ ↦ by simp [F,Complex.norm_exp,Complex.mul_re])
    (intervalIntegrable_const) (Eventually.of_forall fun x _ ↦ by
      have h : Tendsto (fun n : ℕ ↦ t*x/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [F,Function.comp_def] using (Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h)) :
        Tendsto (fun n : ℕ ↦ Complex.exp ((-Complex.I)*((t*x/(n:ℝ):ℝ):ℂ))) _ (𝓝 (Complex.exp ((-Complex.I)*((0:ℝ):ℂ))))))
  simpa [F] using H

/-- Signed actual samples on the physical support interval converge to the angular transform. -/
theorem line_sample_angular_tendsto (u : ℝ → ℂ) (hu : Continuous u)
    (hs : ∀ x : ℝ, 2≤|x| → u x=0) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-((2*n:ℕ):ℤ)) ((2*n:ℕ):ℤ),
      ((n:ℂ)⁻¹*u ((k:ℝ)/(n:ℝ))) * toeplitzPhase (t/(n:ℝ)) (-k))
      atTop (𝓝 (∫ x : ℝ, u x * Complex.exp (-Complex.I * (t*x : ℝ)))) := by
  let F := fun x : ℝ ↦ u x*Complex.exp (-Complex.I*(t*x:ℝ))
  have hF : Continuous F := by dsimp [F];fun_prop
  have hI : (∫ x in (-2:ℝ)..2, F x)=∫ x : ℝ, F x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun x hx ↦ by
      have hab : 2≤|x| := by
        by_cases h : x ≤ -2
        · exact (show 2 ≤ -x by linarith).trans (neg_le_abs x)
        · exact (le_of_lt (lt_of_not_ge fun hx2 ↦ hx ⟨lt_of_not_ge h,hx2⟩)).trans (le_abs_self x)
      simp [F,hs _ hab]
  rw [show (∫ x : ℝ, u x*Complex.exp (-Complex.I * (t*x : ℝ))) = ∫ x in (-2:ℝ)..2, F x from hI.symm]
  apply (line_mesh_riemann F hF).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let p := fun j : ℕ ↦ -2+(j:ℝ)/n
  have hend : p (4*n)=2 := by dsimp [p];push_cast;field_simp;norm_num
  have hend0 : (n:ℝ)⁻¹ • F (p (4*n))=0 := by simp [hend,F,hs 2 (by norm_num)]
  change (∑ j ∈ Finset.range (4*n), (n:ℝ)⁻¹ • F (p j)) = _
  rw [←add_zero (∑ j ∈ Finset.range (4*n), (n:ℝ)⁻¹ • F (p j)),←hend0,←Finset.sum_range_succ]
  apply Finset.sum_bij (fun (j : ℕ) _ ↦ (j:ℤ)-(2*n:ℕ))
  · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ h;omega
  · intro k hk; obtain ⟨hkl,hku⟩ := Finset.mem_Icc.mp hk
    exact ⟨(k+2*n).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intro j _
    have hpt : (((j:ℤ)-(2*n:ℕ):ℤ):ℝ)/(n:ℝ)=p j := by dsimp [p];push_cast;field_simp;ring
    rw [hpt,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    dsimp only [F,p,toeplitzPhase]
    push_cast
    have hx : -Complex.I * ((t:ℂ) * (-2 + (j:ℂ)/n)) = -((j:ℂ)-2*n) * ((t:ℂ)/n)*Complex.I := by
      field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hnr.ne'];ring
    rw [hx];ring
end TuranConvex
