module
public import TuranConvex.ManuscriptHomogeneousSphereCoeffNorm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators

namespace TuranConvex

/-- The ordinary Euclidean coefficient vector of the actual ambient real
Taylor truncation. Full-box zero padding does not change its norm. -/
public noncomputable def manuscriptAmbientTaylorCoefficientVector {d : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin (d+1))) ℂ) (N : ℕ) :
    EuclideanSpace ℝ (ManuscriptTaylorBox (d+1) N) :=
  ∑ n : Fin (N+1), WithLp.toLp 2
    (manuscriptTaylorHomCoeff (p n.val) (Nat.le_of_lt_succ n.isLt))

/-- Pointwise jet max of the same ambient Taylor series on the stipulated
rescaled ray. With the actual quotient ray equality this is literally Γ. -/
@[expose] public noncomputable def manuscriptAmbientTaylorRayMax {d : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin (d+1))) ℂ) (N : ℕ)
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) : ℝ :=
  (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n => ‖((n.factorial : ℝ)/(h θ)^n) • p n (fun _ => θ.val)‖)

/-- The manuscript density uses ambient dimension D=d+1, not the sphere
dimension d. This is not a second normalization of the sphere measure. -/
@[expose] public noncomputable def manuscriptComparisonSphereWeight {d : ℕ}
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) : ℝ≥0 :=
  Real.toNNReal (((h θ)^(d+1))⁻¹)

/-- Exact fixed-degree coefficient recovery from all homogeneous Taylor
columns, with the genuine normalized polar sphere and the paper's density. -/
public theorem manuscript_ambient_taylor_le_weighted_ray_max (d N : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let ν := (volume : Measure E).toSphere
    let σ := (ν univ)⁻¹ • ν
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : FormalMultilinearSeries ℝ E ℂ) (h : sphere (0 : E) 1 → ℝ),
        Continuous h → (∀ θ, (1/2 : ℝ) ≤ h θ ∧ h θ ≤ 2) →
        let Γ := manuscriptAmbientTaylorRayMax p N h
        let ω := σ.withDensity (fun θ => ↑(manuscriptComparisonSphereWeight h θ))
        Continuous Γ ∧ Integrable Γ ω ∧
          ‖manuscriptAmbientTaylorCoefficientVector p N‖ ≤ C * ∫ θ, Γ θ ∂ω := by
  intro E ν σ
  let A := fun n : Fin (N+1) =>
    (manuscript_taylor_homogeneous_sphere_coeff_norm d N n.val).choose
  have hA (n : Fin (N+1)) : 0 < A n :=
    (manuscript_taylor_homogeneous_sphere_coeff_norm d N n.val).choose_spec.1
  let B : ℝ := 2^(N+(d+1))
  have hB : 0 ≤ B := pow_nonneg (by norm_num) _
  let C : ℝ := 1 + ∑ n : Fin (N+1), A n * B
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun n _ => mul_nonneg (hA n).le hB))
  refine ⟨C,hC,?_⟩
  intro p h hcont hball Γ ω
  let X := sphere (0 : E) 1
  let v := fun n : Fin (N+1) =>
    WithLp.toLp 2 (manuscriptTaylorHomCoeff (p n.val) (Nat.le_of_lt_succ n.isLt))
  let W := fun θ : X => Γ θ/(h θ)^(d+1)
  have hp (θ : X) : 0 < h θ := lt_of_lt_of_le (by norm_num) (hball θ).1
  have hdiag (n : ℕ) : Continuous (fun θ : X => p n (fun _ => θ.val)) :=
    (p n).cont.comp (continuous_pi fun _ => continuous_subtypeVal)
  have hjet (n : ℕ) :
      Continuous (fun θ : X => ‖((n.factorial : ℝ)/(h θ)^n) • p n (fun _ => θ.val)‖) :=
    ((continuous_const.div (hcont.pow n) (fun θ => pow_ne_zero _ (hp θ).ne')).smul
      (hdiag n)).norm
  have hΓ : Continuous Γ :=
    Continuous.finset_sup'_apply ⟨0,Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n _ => hjet n)
  have hmax (θ : X) (n : ℕ) (hn : n ≤ N) :
      ‖((n.factorial : ℝ)/(h θ)^n) • p n (fun _ => θ.val)‖ ≤ Γ θ :=
    Finset.le_sup' (fun j : ℕ => ‖((j.factorial : ℝ)/(h θ)^j) • p j (fun _ => θ.val)‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hΓpos (θ : X) : 0 ≤ Γ θ := (norm_nonneg _).trans (hmax θ 0 (Nat.zero_le N))
  have hW0 (θ : X) : 0 ≤ W θ := div_nonneg (hΓpos θ) (pow_nonneg (hp θ).le _)
  have hCW : Continuous W :=
    hΓ.div (hcont.pow (d+1)) (fun θ => pow_ne_zero _ (hp θ).ne')
  have hWI : Integrable W σ :=
    hCW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt0 : 0 ≤ ∫ θ, W θ ∂σ := integral_nonneg hW0
  have hWeightM : Measurable (manuscriptComparisonSphereWeight h) :=
    (continuous_real_toNNReal.comp ((hcont.pow (d+1)).inv₀
      (fun θ => pow_ne_zero _ (hp θ).ne'))).measurable
  have hWeightEvaluates (θ : X) : manuscriptComparisonSphereWeight h θ • Γ θ = W θ := by
    change (manuscriptComparisonSphereWeight h θ : ℝ) * Γ θ = Γ θ/(h θ)^(d+1)
    rw [manuscriptComparisonSphereWeight, Real.coe_toNNReal _ (inv_nonneg.mpr (pow_nonneg (hp θ).le _)),
      div_eq_mul_inv, mul_comm]
  have hΓI : Integrable Γ ω := by
    apply (integrable_withDensity_iff_integrable_smul hWeightM).mpr
    exact hWI.congr (ae_of_all σ fun θ => (hWeightEvaluates θ).symm)
  have hΩ : (∫ θ, Γ θ ∂ω) = ∫ θ, W θ ∂σ := by
    rw [show ω = σ.withDensity (fun θ => ↑(manuscriptComparisonSphereWeight h θ)) from rfl,
      integral_withDensity_eq_integral_smul hWeightM]
    exact integral_congr_ae (ae_of_all σ hWeightEvaluates)
  have hpoint (θ : X) (n : ℕ) (hn : n ≤ N) :
      |(p n (fun _ => θ.val)).re| ≤ B * W θ := by
    let z := p n (fun _ => θ.val)
    have hh : 0 < (h θ)^n := pow_pos (hp θ) _
    have hfact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hnorm : ‖z‖ ≤ (h θ)^n * Γ θ := calc
      ‖z‖ ≤ (n.factorial : ℝ)*‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hfact
      _ = (h θ)^n * ‖((n.factorial : ℝ)/(h θ)^n) • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hh.le),
          ← mul_assoc, mul_div_cancel₀ _ hh.ne']
      _ ≤ (h θ)^n * Γ θ := mul_le_mul_of_nonneg_left (hmax θ n hn) hh.le
    calc
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ ≤ (h θ)^n * Γ θ := hnorm
      _ = (h θ)^(n+(d+1)) * W θ := by
        change _ = _ * (Γ θ/(h θ)^(d+1))
        rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (hp θ).ne')]
      _ ≤ B * W θ := by
        refine mul_le_mul_of_nonneg_right ?_ (hW0 θ)
        exact (pow_le_pow_left₀ (hp θ).le (hball θ).2 _).trans
          (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hn (d+1)))
  have hv (n : Fin (N+1)) : ‖v n‖ ≤ (A n * B) * ∫ θ, W θ ∂σ := by
    have hn := Nat.le_of_lt_succ n.isLt
    have hI : Integrable (fun θ : X => |(p n.val (fun _ => θ.val)).re|) σ :=
      ((Complex.continuous_re.comp (hdiag n.val)).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdom : (∫ θ : X, |(p n.val (fun _ => θ.val)).re| ∂σ) ≤
        B * ∫ θ, W θ ∂σ := by
      rw [← integral_const_mul]
      exact integral_mono hI (hWI.const_mul B) (fun θ => hpoint θ n.val hn)
    have hbase : ‖v n‖ ≤ A n *
        ∫ θ : X, |∑ α, (v n).ofLp α * manuscriptTaylorMonomial α θ.val| ∂σ :=
      (manuscript_taylor_homogeneous_sphere_coeff_norm d N n.val).choose_spec.2
        (v n) (fun α ha => manuscript_taylor_hom_coeff_zero_off_degree (p n.val) hn α ha)
    have hi_eq :
        (∫ θ : X, |∑ α, (v n).ofLp α * manuscriptTaylorMonomial α θ.val| ∂σ) =
          ∫ θ : X, |(p n.val (fun _ => θ.val)).re| ∂σ := by
      apply integral_congr_ae
      exact ae_of_all σ fun θ => congrArg abs
        (manuscript_taylor_hom_monomial_recovery (p n.val) hn θ.val).symm
    rw [hi_eq] at hbase
    exact hbase.trans ((mul_le_mul_of_nonneg_left hdom (hA n).le).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨hΓ,hΓI,?_⟩
  rw [hΩ]
  change ‖∑ n : Fin (N+1), v n‖ ≤ C * ∫ θ, W θ ∂σ
  refine (norm_sum_le _ v).trans ((Finset.sum_le_sum (fun n _ => hv n)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hInt0

end TuranConvex
