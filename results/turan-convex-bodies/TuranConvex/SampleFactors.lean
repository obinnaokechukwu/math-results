module
public import TuranConvex.Interface
import all TuranConvex.Interface
import TuranConvex.FejerRiesz
import TuranConvex.Toeplitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open MeasureTheory Polynomial
open scoped ComplexOrder
namespace TuranConvex


private theorem phase_period_integral (k : ℤ) :
    (∫ θ : ℝ in 0..2*Real.pi, toeplitzPhase θ k) = if k=0 then (2*Real.pi : ℝ) else 0 := by
  by_cases h : k=0
  · subst k; simp [toeplitzPhase]
  simp only [h,↓reduceIte,Complex.ofReal_zero]
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h
  have H : (fun θ : ℝ ↦ toeplitzPhase θ k) = (fun θ : ℝ ↦ Complex.exp (((k:ℂ)*Complex.I)*θ)) := by
    funext θ; unfold toeplitzPhase; congr 1; ring
  rw [H,integral_exp_mul_complex (mul_ne_zero hk Complex.I_ne_zero)]
  push_cast
  rw [show (k:ℂ)*Complex.I*(2*Real.pi)=(k:ℂ)*(2*Real.pi*Complex.I) by ring,Complex.exp_int_mul_two_pi_mul_I]
  simp

private theorem phase_lag_product (θ : ℝ) (i j : ℤ) :
    toeplitzPhase θ (-i) * star (toeplitzPhase θ (-j)) = toeplitzPhase θ (j-i) := by
  unfold toeplitzPhase
  rw [Complex.star_def,←Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add]
  push_cast; simp only [map_neg,map_intCast]
  congr 1; ring

private theorem mean_fourier_sq (D : ℕ) (a : Fin D → ℂ) :
    (∫ θ : ℝ in 0..2*Real.pi, ((‖∑ j, a j * toeplitzPhase θ (-((j.val:ℕ):ℤ))‖^2 : ℝ):ℂ)) =
      ((2*Real.pi : ℝ):ℂ) * ∑ j, ((‖a j‖^2 : ℝ):ℂ) := by
  classical
  let t := fun (i j : Fin D) (θ : ℝ) ↦ (a i*star (a j))*toeplitzPhase θ ((j.val:ℤ)-i.val)
  have he (θ : ℝ) : ((‖∑ j, a j * toeplitzPhase θ (-((j.val:ℕ):ℤ))‖^2 : ℝ):ℂ) = ∑ i, ∑ j, t i j θ := by
    rw [Complex.sq_norm,←Complex.mul_conj]
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [t]
    rw [←phase_lag_product]
    simp only [Complex.star_def]; ring
  simp_rw [he]
  have hc (i j : Fin D) : Continuous (t i j) := by dsimp [t,toeplitzPhase]; fun_prop
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (continuous_finsetSum _ fun j _ ↦ hc i j).intervalIntegrable ..), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hc i j).intervalIntegrable ..)]
  simp_rw [t,intervalIntegral.integral_const_mul,phase_period_integral]
  rw [Finset.sum_eq_single i]
  · simp [Complex.mul_conj,Complex.sq_norm,mul_comm]
  · intro j _ hji
    have hn : (j.val:ℤ)-i.val ≠ 0 := by intro h; apply hji; apply Fin.ext; omega
    simp [hn]
  · simp

private noncomputable def sampleZ (θ : ℝ) : ℂ := Complex.exp (-(θ:ℂ)*Complex.I)

private theorem sample_phase_pow (θ : ℝ) (k : ℤ) :
    toeplitzPhase θ (-k) = (sampleZ θ)^k := by
  unfold toeplitzPhase sampleZ
  rw [←Complex.exp_intCast_mul]; push_cast; congr 1; ring

private theorem sampleZ_norm (θ : ℝ) : ‖sampleZ θ‖=1 := by
  simpa only [sampleZ,←Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)

private theorem sampleZ_surj {z : ℂ} (hz : ‖z‖=1) : ∃ θ : ℝ, sampleZ θ=z := by
  refine ⟨-z.arg,?_⟩
  simpa [sampleZ,hz] using Complex.norm_mul_exp_arg_mul_I z

private theorem shifted_sample_eval (m : ℕ) (c : ℤ → ℂ) {z : ℂ} (hz : z≠0) :
    (Polynomial.ofFn (2*m+1) (fun j ↦ c ((j.val:ℤ)-m))).eval z / z^m =
      ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), c k * z^k := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial,Finset.sum_div]
  apply Finset.sum_bij (fun j _ ↦ (j.val:ℤ)-m)
  · intro j _; apply Finset.mem_Icc.mpr; have := j.isLt; omega
  · intro i _ j _ h; apply Fin.ext; omega
  · intro k hk; obtain ⟨hkl,hku⟩ := Finset.mem_Icc.mp hk
    refine ⟨⟨(k+m).toNat,by omega⟩,Finset.mem_univ _,by dsimp; omega⟩
  · intro j _; rw [zpow_sub₀ hz,zpow_natCast,zpow_natCast,mul_div_assoc]

private theorem restricted_sample_factor (N m : ℕ) (hm : m<N) (c : ℤ → ℂ)
    (hnz : c (m:ℤ)≠0) (hsym : ∀ k, c (-k)=star (c k))
    (hp : ∀ θ, 0≤∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), c k*toeplitzPhase θ (-k)) :
    ∃ a : Fin N → ℂ, ∀ θ, ((‖∑ j, a j * toeplitzPhase θ (-((j.val:ℕ):ℤ))‖^2 : ℝ):ℂ) =
        ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), c k * toeplitzPhase θ (-k) := by
  classical
  let p := Polynomial.ofFn (2*m+1) (fun j ↦ c ((j.val:ℤ)-m))
  have hc (j : ℕ) (hj : j ≤ 2*m) : p.coeff j = c ((j:ℤ)-m) := Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega)
  have hd : p.natDegree = 2*m := by
    apply le_antisymm (Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _))
    apply Polynomial.le_natDegree_of_ne_zero; rw [hc _ le_rfl,show ((2*m:ℕ):ℤ)-m=(m:ℤ) by omega]; exact hnz
  have hc' (j : ℕ) (hj : j≤2*m) : p.coeff j = star (p.coeff (2*m-j)) := by
    rw [hc j hj,hc _ (by omega),show ((2*m-j:ℕ):ℤ)-m= -((j:ℤ)-m) by omega,hsym,star_star]
  have heval (θ : ℝ) : p.eval (sampleZ θ)/(sampleZ θ)^m =
      ∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), c k*toeplitzPhase θ (-k) := by
    simp_rw [sample_phase_pow]
    exact shifted_sample_eval m c (Complex.exp_ne_zero _)
  obtain ⟨q,hq,hfac⟩ := fejerRiesz_shifted_factor p m hd hc' (by
    intro z hz; obtain ⟨θ,rfl⟩ := sampleZ_surj hz; rw [heval]; exact hp θ)
  refine ⟨fun j ↦ q.coeff j.val,?_⟩
  intro θ; rw [←heval,hfac _ (sampleZ_norm θ)]
  have eqeval : q.eval (sampleZ θ) = ∑ j : Fin N, q.coeff j.val * toeplitzPhase θ (-((j.val:ℕ):ℤ)) := by
    conv_lhs => rw [q.as_sum_range' N (by omega),Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial,Finset.sum_range,sample_phase_pow,zpow_natCast]
  rw [eqeval]

private theorem sample_mass_from_angles (N R : ℕ) (a : Fin N → ℂ) (c : ℤ → ℂ)
    (H : ∀ θ : ℝ, ((‖∑ j, a j * toeplitzPhase θ (-((j.val:ℕ):ℤ))‖^2 : ℝ):ℂ) =
      ∑ k ∈ Finset.Icc (-(R:ℤ)) (R:ℤ), c k * toeplitzPhase θ (-k)) :
    ∑ j, ‖a j‖^2 = (c 0).re := by
  classical
  have hh (k : ℤ) : Continuous (fun θ ↦ c k * toeplitzPhase θ (-k)) := by unfold toeplitzPhase; fun_prop
  have Hmean := mean_fourier_sq N a
  simp_rw [H] at Hmean
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hh k).intervalIntegrable ..)] at Hmean
  simp_rw [intervalIntegral.integral_const_mul, phase_period_integral] at Hmean
  rw [Finset.sum_eq_single (0:ℤ)] at Hmean
  · simp only [neg_zero,↓reduceIte,Complex.ofReal_mul,Complex.ofReal_ofNat] at Hmean
    rw [mul_comm] at Hmean
    have hπ : (2:ℂ)*Real.pi≠0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hj := mul_left_cancel₀ hπ Hmean
    simpa only [Complex.re_sum,Complex.ofReal_re] using (congrArg Complex.re hj).symm
  · intro k _ hk; simp [hk]
  · simp

/-- The finite half-supported factors for the actual mesh samples of a physical line profile. -/
theorem line_sample_factor_coefficients (u : ℝ → ℂ)
    (hpd : ∀ (M : ℕ) (x : Fin M → ℝ), (Matrix.of (fun i j ↦ u (x i - x j))).PosSemidef)
    (hsupp : ∀ x : ℝ, 2 ≤ |x| → u x = 0) (n : ℕ) (hn : 0 < n) :
    ∃ a : Fin (2*n) → ℂ,
      (n:ℝ) * ∑ j, ‖a j‖^2 = (u 0).re ∧
      ∀ θ : ℝ, ((‖∑ j, a j * toeplitzPhase θ (-((j.val:ℕ):ℤ))‖^2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-((2*n:ℕ):ℤ)) ((2*n:ℕ):ℤ),
          ((n:ℂ)⁻¹ * u ((k:ℝ)/(n:ℝ))) * toeplitzPhase θ (-k) := by
  classical
  let c : ℤ → ℂ := fun k ↦ (n:ℂ)⁻¹ * u ((k:ℝ)/(n:ℝ))
  let R := 2*n-1
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs (k : ℤ) (hk : R<k.natAbs) : c k=0 := by
    have hz : (2*n:ℕ)≤k.natAbs := by dsimp [R] at hk; omega
    have hz' : 2*(n:ℝ)≤|(k:ℝ)| := by
      have Hi : ((2*n : ℕ):ℤ) ≤ (k.natAbs:ℤ) := by exact_mod_cast hz
      rw [Int.natCast_natAbs] at Hi
      exact_mod_cast Hi
    have hx : 2 ≤ |(k:ℝ) / n| := by rw [abs_div,abs_of_pos hnr];exact (le_div_iff₀ hnr).mpr hz'
    simp [c,hsupp _ hx]
  have herm (x : ℝ) : u (-x)=star (u x) := by
    have hM := (hpd 2 (![x,0] : Fin 2 → ℝ)).isHermitian.apply 1 0
    simpa [Matrix.of_apply] using hM.symm
  have hsym (k : ℤ) : c (-k)=star (c k) := by
    simp [c,neg_div,herm]
  have signed (M : ℕ) (_hM : 0<M) : (signedToeplitz c M).PosSemidef := by
    let x : Fin M → ℝ := fun i ↦ (i.val:ℝ)/n
    have Hp := (hpd M x).smul (inv_nonneg.mpr hnr.le)
    convert Hp using 1
    ext i j
    simp [signedToeplitz,toeplitzLag,c,x,Complex.real_smul,sub_div]
  have hpos := toeplitz_polynomial_nonneg R c hs signed
  let S := Finset.Icc (-((2*n:ℕ):ℤ)) ((2*n:ℕ):ℤ)
  have restrict (m : ℕ) (hm : m≤2*n) (hz : ∀ k : ℤ, m<k.natAbs → c k=0) (θ : ℝ) :
      (∑ k ∈ Finset.Icc (-(m:ℤ)) (m:ℤ), c k*toeplitzPhase θ (-k)) =
        ∑ k ∈ S, c k*toeplitzPhase θ (-k) := by
    apply Finset.sum_subset
    · intro k hk; obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro k _ hk; rw [hz k (by simp only [Finset.mem_Icc,not_and_or,not_le] at hk; omega),zero_mul]
  have smallR : R ≤ 2*n := by dsimp [R];omega
  have hfull (θ : ℝ) : 0 ≤ ∑ k ∈ S, c k*toeplitzPhase θ (-k) := by
    rw [←restrict R smallR hs];exact hpos θ
  have hall : ∃ a : Fin (2*n) → ℂ, ∀ θ : ℝ,
      ((‖∑ j, a j * toeplitzPhase θ (-((j.val:ℕ):ℤ))‖^2 : ℝ):ℂ) = ∑ k ∈ S, c k*toeplitzPhase θ (-k) := by
    by_cases hb : ∃ k : ℕ, k≤R ∧ c (k:ℤ)≠0
    · let m := Nat.findGreatest (fun k : ℕ ↦ c (k:ℤ)≠0) R
      have hm : m≤R := Nat.findGreatest_le _
      obtain ⟨j,hj,hj'⟩ := hb
      have hcm : c (m:ℤ)≠0 := Nat.findGreatest_spec (P:=fun j : ℕ ↦ c (j:ℤ) ≠ 0) hj hj'
      have hnz (i : ℕ) (hi : m < i) : c (i:ℤ)=0 := by
        by_cases hir : i≤R
        · by_contra H; exact (Nat.not_le_of_lt hi) (Nat.le_findGreatest (P:=fun j : ℕ ↦ c (j:ℤ) ≠ 0) hir H)
        · apply hs; simpa using (Nat.lt_of_not_ge hir)
      have hz (k : ℤ) (hk : m<k.natAbs) : c k=0 := by
        cases k with
        | ofNat i => exact hnz i hk
        | negSucc i =>
          rw [show Int.negSucc i = -((i+1:ℕ):ℤ) by omega,hsym,hnz (i+1) hk,star_zero]
      have hmN : m<2*n := by dsimp [R] at hm;omega
      obtain ⟨a,ha⟩ := restricted_sample_factor (2*n) m hmN c hcm hsym (fun θ ↦ by rw [restrict m hmN.le hz];exact hfull θ)
      exact ⟨a,fun θ ↦ (ha θ).trans (restrict m hmN.le hz θ)⟩
    · have hnz (i : ℕ) : c (i:ℤ)=0 := by
        by_cases hi : i≤R
        · by_contra H;exact hb ⟨i,hi,H⟩
        · apply hs;simpa using (Nat.lt_of_not_ge hi)
      have hz (k : ℤ) : c k=0 := by
        cases k with
        | ofNat i => exact hnz i
        | negSucc i =>
          rw [show Int.negSucc i = -((i+1:ℕ):ℤ) by omega,hsym,hnz (i+1),star_zero]
      exact ⟨0,fun θ ↦ by simp [hz]⟩
  obtain ⟨a,ha⟩ := hall
  refine ⟨a,?_,ha⟩
  rw [sample_mass_from_angles (2*n) (2*n) a c ha]
  simp only [c,Int.cast_zero,zero_div]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_re]
  simp [hnr.ne']
end TuranConvex
