module

public import TuranConvex.ManuscriptActualScaledCapBoundaryJetRows
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptIteratedRealParamPartialJoint
import TuranConvex.ManuscriptActualPositiveMaskedCapIntegralTransverseFirst
import TuranConvex.ManuscriptActualHaarToSphereMassFinrank
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.ManuscriptActualPhysicalCapAnnularRowExact
import TuranConvex.ManuscriptPhysicalCapDerivativeFromAnnularRows
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Uniform physical decay of the actual parameter-jet integral on
either signed cap, before multiplying by the original i/t boundary
factor. The annular rows are literal, the DCT is on the true radial
measure, and the transverse Haar mass is fixed by dimension. -/
public theorem manuscript_actual_finite_polynomial_boundary_cap_decay
    (d m : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j))
    (ε : ℝ) (hε : |ε|=1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let U := ℝ × E × E
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    ∀ (q a : U → ℝ), (∀ j : ℕ, ContDiff ℝ j q ∧ ContDiff ℝ j a) →
      ∀ b : ℝ, 0<b →
      (∀ (s : ℝ), |s|<b → ∀ θ w : E, ‖θ‖=1 →
        q (s,θ,w)=inner ℝ θ (X s w)/h s θ) →
      ∃ δ>0, ∀ j : ℕ, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S, ∀ t : ℝ, t≠0 →
        let z := Complex.I*Complex.ofReal (-t)
        let F := fun w : E => iteratedDeriv j (fun u : ℝ =>
          Complex.exp (z*Complex.ofReal (q (u,θ.val,w)))*Complex.ofReal (a (u,θ.val,w))) s
        (Real.sqrt |t|)^d *
          ‖∫ w : S, manuscriptLatitudeCapMask (inner ℝ (ε • θ.val) w.val) • F w.val
            ∂(volume : Measure E).toSphere‖ ≤ C := by
  classical
  intro E U S p G h X q a hSm b hb hQ
  obtain ⟨Φ,W,C,δ,hδ,hSmooth,hC,hSupp,hW,hEst,hRows⟩ :=
    manuscript_actual_scaled_cap_boundary_jet_rows d m (d-1) P he ε hε
      q a (fun n => (hSm n).2) b hb hQ
  let N := fun p : ℕ => p+d+1
  let mass := (d:ℝ)*(volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)
  refine ⟨δ,hδ,?_⟩
  intro j
  have hAll (p : ℕ) := hEst j p (N p)
  choose B hB hJBound using hAll
  let Q := ∑ p ∈ Finset.range (j+1), B p*
    (1/(1-(1/2:ℝ)^(d+2*p))+1/(1-(1/2:ℝ)^(d+2)))
  let L := max Q 0
  refine ⟨mass*L,mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg)
    (le_max_right _ _),?_⟩
  intro s hs θ t ht z F
  let e := ε • θ.val
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  have heNorm : ‖e‖=1 := by rw [show e=ε • θ.val from rfl,norm_smul,Real.norm_eq_abs,hε,hθ,mul_one]
  have hdE : 2≤Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    omega
  let W₀ := LinearMap.ker ((innerSL ℝ e).toLinearMap)
  let S₀ := sphere (0:W₀) 1
  let σ := (volume : Measure W₀).toSphere
  let ri := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
  let k := fun r : ℝ => Real.sqrt (1-r^2)
  let D := fun (η : S₀) (r : ℝ) => F (k r • e+r • (η.val:E))
  let f := fun (η : S₀) (r : ℝ) => (r^(d-1)/k r) •
    (manuscriptLatitudeCapMask (k r) • D η r)
  let e₀ : U → ℂ := fun v => Complex.exp (z*Complex.ofReal (q v))*Complex.ofReal (a v)
  have hE₀ (n : ℕ) : ContDiff ℝ n e₀ :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hSm n).1)).cexp).mul
      (Complex.ofRealCLM.contDiff.comp (hSm n).2)
  obtain ⟨J,hJ,hJ₀⟩ := manuscript_iterated_real_param_partial_joint e₀ hE₀ j
  have hF : Continuous F := by
    have hEq : F=(fun w : E => J (s,θ.val,w)) := funext (fun w => hJ₀ s (θ.val,w))
    rw [hEq]
    exact (hJ 0).continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))
  have hRk := (manuscript_spherical_axis_tangent_haar e heNorm).1
  have hDimW : Module.finrank ℝ W₀=d := by
    change Module.finrank ℝ W₀+1=Module.finrank ℝ E at hRk
    rw [finrank_euclideanSpace_fin] at hRk
    omega
  have hDimW' : Module.finrank ℝ (LinearMap.ker ((innerSL ℝ e).toLinearMap)) = d := hDimW
  have hCap := manuscript_actual_positive_masked_cap_integral_transverse_first hdE e heNorm F hF
  have hCapEq : (∫ w : S, manuscriptLatitudeCapMask (inner ℝ e w.val) • F w.val
      ∂(volume : Measure E).toSphere)=∫ η : S₀, ∫ r, f η r ∂ri ∂σ := by
    simpa only [f,D,k,σ,ri,hDimW'] using hCap.2.2
  have hMass : σ.real univ=mass := by
    calc
      σ.real univ = (Module.finrank ℝ W₀:ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ W₀)))).real (ball 0 1) :=
        manuscript_actual_haar_toSphere_mass_finrank W₀
      _ = mass := congrArg (fun n : ℕ => (n:ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)) hDimW
  let R := fun l : ℕ => (2/3:ℝ)*(1/2:ℝ)^l
  let ν := fun l => -t*(R l)^2
  let K := fun (η : S₀) (p l : ℕ) => ∫ w : ℝ,
    Complex.exp ((Complex.I*Complex.ofReal (ν l))*Complex.ofReal (Φ (s,θ.val,η.val,R l,w))) *
      (Complex.ofReal (W (R l,w))*C j p (s,θ.val,η.val,R l,w))
  have hR (l : ℕ) : 0<R l := mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hR₂ (l : ℕ) : R l≤2/3 := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
      (by norm_num : (0:ℝ)≤2/3)).trans_eq (mul_one _)
  have hEtaNorm (η : S₀) : ‖(η.val:E)‖=1 := mem_sphere_zero_iff_norm.mp η.property
  have hOrth (η : S₀) : inner ℝ θ.val (η.val:E)=0 := by
    have hh : inner ℝ e (η.val:E)=0 := η.val.property
    rw [show e=ε • θ.val from rfl,real_inner_smul_left] at hh
    have hε₀ : ε≠0 := by intro hh; rw [hh,abs_zero] at hε; exact zero_ne_one hε
    exact (mul_eq_zero.mp hh).resolve_left hε₀
  have hFibre (η : S₀) : (Real.sqrt |t|)^d*‖∫ r, f η r ∂ri‖≤L := by
    have hI : Integrable (f η) ri := by simpa only [f,D,k,ri,hDimW'] using hCap.2.1 η
    have hCut (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) (hm : (2/3:ℝ)<r) : f η r=0 := by
      have hS := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) hm.le 2
      have hR₁ := pow_le_pow_left₀ hr.1.le hr.2.le 2
      have hSq : (k r)^2=1-r^2 := Real.sq_sqrt (by simpa only [one_pow] using sub_nonneg.mpr hR₁)
      have hMask : k r≤3/4 := by
        by_contra! hc
        have hA := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤3/4) (Real.sqrt_nonneg _)).2 hc
        nlinarith only [hS,hSq,hA]
      simp only [f,manuscript_latitude_physical_masks_data.1 _ hMask,zero_smul,smul_zero]
    have hIK (p l : ℕ) : ‖K η p l‖≤B p*min 1 ((|t| * (R l)^2)⁻¹)^(p+d+1) := by
      have hν : ν l≠0 := mul_ne_zero (neg_ne_zero.mpr ht) (pow_ne_zero _ (hR l).ne')
      have hνabs : |ν l|=|t| * (R l)^2 := by
        simp only [ν,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg (hR l).le _)]
      rw [min_pow_of_nonneg (by norm_num : (0:ℝ)≤1)
        (inv_nonneg.mpr (mul_nonneg (abs_nonneg t) (pow_nonneg (hR l).le 2))) (p+d+1),one_pow]
      simpa only [K,hνabs,N] using
        hJBound p s hs θ.val η.val hθ (hEtaNorm η) (hOrth η) (R l) (hR l) (hR₂ l) (ν l) hν
    have hAnn (l : ℕ) :
        (∫ v in Ioo (0:ℝ) 1, manuscriptCapDyadicAnnularCutoff (v/R l) • f η v)=
        Complex.ofReal ((R l)^d)*Complex.exp (z*Complex.ofReal ε)*
          (∑ p ∈ Finset.range (j+1), (Complex.I*Complex.ofReal (ν l))^p*K η p l) := by
      let M := fun w : ℝ => (s,θ.val,(η.val:E),R l,w)
      have hM : Continuous M :=
        continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      have hCE : Continuous (fun w => Complex.exp ((Complex.I*Complex.ofReal (ν l))*
        Complex.ofReal (Φ (M w)))) := Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp ((hSmooth 0).1.continuous.comp hM)))
      have hdNat : d-1+1=d := by omega
      have hh := manuscript_actual_physical_cap_annular_row_exact (d-1) j (R l) (hR l) (hR₂ l)
        (D η) _ (fun p w => C j p (M w)) (fun w => W (R l,w))
        (Complex.exp (z*Complex.ofReal ε)) (Complex.I*Complex.ofReal (ν l)) hCE
        (fun p => (hC j p 0).continuous.comp hM)
        ((hSmooth 0).2.continuous.comp (continuous_const.prodMk continuous_id))
        (hSupp (R l)) (hW (R l))
      rw [hdNat] at hh
      apply hh
      intro w hw
      have hCoef : z*Complex.ofReal ((R l)^2)=Complex.I*Complex.ofReal (ν l) := by
        simp only [z,ν,Complex.ofReal_mul,mul_assoc]
      have hJR := hRows s hs θ.val η.val hθ (hEtaNorm η) (hOrth η)
        (R l) (hR l) (hR₂ l) w hw z j
      rw [hCoef] at hJR
      simpa only [M,D,F,e,smul_smul,mul_comm (k (R l*w))] using hJR
    have hu : ‖Complex.exp (z*Complex.ofReal ε)‖=1 := by
      have hZ : z*Complex.ofReal ε=Complex.ofReal ((-t)*ε)*Complex.I := by
        simp only [z,Complex.ofReal_mul]; ring
      rw [hZ,Complex.norm_exp_ofReal_mul_I]
    exact (manuscript_physical_cap_derivative_from_annular_rows d j hd t ht
      (f η) hI hCut _ hu B hB (K η) (hIK) (hAnn)).trans (le_max_left _ _)
  rw [hCapEq]
  have htP : 0<(Real.sqrt |t|)^d := pow_pos (Real.sqrt_pos.mpr (abs_pos.mpr ht)) _
  have hB₀ : ∀ᵐ η ∂σ, ‖∫ r, f η r ∂ri‖≤L/(Real.sqrt |t|)^d :=
    Filter.Eventually.of_forall (fun η => (le_div_iff₀ htP).mpr
      (by rw [mul_comm]; exact hFibre η))
  have hN := norm_integral_le_of_norm_le (integrable_const (L/(Real.sqrt |t|)^d)) hB₀
  rw [integral_const,smul_eq_mul,hMass] at hN
  calc
    _ ≤ (Real.sqrt |t|)^d*(mass*(L/(Real.sqrt |t|)^d)) :=
      mul_le_mul_of_nonneg_left hN htP.le
    _ = _ := by calc
      _ = mass*((L/(Real.sqrt |t|)^d)*(Real.sqrt |t|)^d) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ htP.ne']

end TuranConvex
