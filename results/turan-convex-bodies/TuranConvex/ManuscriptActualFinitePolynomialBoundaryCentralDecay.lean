module

public import TuranConvex.ManuscriptActualFiniteCentralBoundaryJetRows
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptIteratedRealParamPartialJoint
import TuranConvex.ManuscriptActualCentralMaskedLatitudeIntegralTransverseFirst
import TuranConvex.ManuscriptActualHaarToSphereMassFinrank
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import TuranConvex.ManuscriptActualPhysicalCentralRowExact
import TuranConvex.ManuscriptPhysicalCentralFiniteSumDecay
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- The true central part of each parameter derivative of the
original normalized Fourier boundary profile. At |t|≥1, its
ordinary scalar integration by parts pays the same decay scale as
the two polar caps, without substituting an artificial phase. -/
public theorem manuscript_actual_finite_polynomial_boundary_central_decay
    (d m : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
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
      ∃ δ>0, ∀ j : ℕ, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S, ∀ t : ℝ, 1≤|t| →
        let z := Complex.I*Complex.ofReal (-t)
        let F := fun w : E => iteratedDeriv j (fun u : ℝ =>
          Complex.exp (z*Complex.ofReal (q (u,θ.val,w)))*Complex.ofReal (a (u,θ.val,w))) s
        (Real.sqrt |t|)^d *
          ‖∫ w : S, manuscriptLatitudeCentralMask (inner ℝ θ.val w.val) • F w.val
            ∂(volume : Measure E).toSphere‖ ≤ C := by
  classical
  intro E U S p G h X q a hSm b hb hQ
  obtain ⟨Φ,W,C,δ,hδ,hSmooth,hC,hSupp,hW,hEst,hRows⟩ :=
    manuscript_actual_finite_central_boundary_jet_rows d m (d-1) P he
      q a (fun n => (hSm n).2) b hb hQ
  let mass := (d:ℝ)*(volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)
  refine ⟨δ,hδ,?_⟩
  intro j
  have hAll (p : ℕ) := hEst j p (j+d)
  choose B hB hJBound using hAll
  let L := ∑ p ∈ Finset.range (j+1), B p
  have hL : 0≤L := Finset.sum_nonneg (fun p _ => hB p)
  refine ⟨mass*L,mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg) hL,?_⟩
  intro s hs θ t ht z F
  have hAbs : 0 < |t| := zero_lt_one.trans_le ht
  have ht₀ : t≠0 := abs_pos.mp hAbs
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  have hdE : 2≤Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  let W₀ := LinearMap.ker ((innerSL ℝ θ.val).toLinearMap)
  let S₀ := sphere (0:W₀) 1
  let σ := (volume : Measure W₀).toSphere
  let ri := (volume : Measure ℝ).restrict (Ioo (-1:ℝ) 1)
  let k := fun y : ℝ => Real.sqrt (1-y^2)
  let D := fun (η : S₀) (y : ℝ) => F (y • θ.val+k y • (η.val:E))
  let f := fun (η : S₀) (y : ℝ) => ((k y)^(d-1)/k y) •
    (manuscriptLatitudeCentralMask y • D η y)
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
  have hRk := (manuscript_spherical_axis_tangent_haar θ.val hθ).1
  have hDimW : Module.finrank ℝ W₀=d := by
    change Module.finrank ℝ W₀+1=Module.finrank ℝ E at hRk
    rw [finrank_euclideanSpace_fin] at hRk
    omega
  have hDimW' : Module.finrank ℝ (LinearMap.ker ((innerSL ℝ θ.val).toLinearMap)) = d := hDimW
  have hCentre := manuscript_actual_central_masked_latitude_integral_transverse_first hdE θ.val hθ F hF
  have hEq : (∫ w : S, manuscriptLatitudeCentralMask (inner ℝ θ.val w.val) • F w.val
      ∂(volume : Measure E).toSphere)=∫ η : S₀, ∫ y, f η y ∂ri ∂σ := by
    simpa only [f,D,k,σ,ri,hDimW'] using hCentre.2.2
  have hMass : σ.real univ=mass := by
    calc
      σ.real univ = (Module.finrank ℝ W₀:ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ W₀)))).real (ball 0 1) :=
        manuscript_actual_haar_toSphere_mass_finrank W₀
      _ = mass := congrArg (fun n : ℕ => (n:ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)) hDimW
  have hFibre (η : S₀) : (Real.sqrt |t|)^d*‖∫ y, f η y ∂ri‖≤L := by
    have hη : ‖(η.val:E)‖=1 := mem_sphere_zero_iff_norm.mp η.property
    have ho : inner ℝ θ.val (η.val:E)=0 := η.val.property
    let M := fun y : ℝ => (s,θ.val,(η.val:E),y)
    let F₀ := fun y : ℝ => Complex.exp (z*Complex.ofReal (Φ (M y)))
    let C₀ := fun p y => C j p (M y)
    let J₀ := fun p : ℕ => ∫ y : ℝ, F₀ y*(Complex.ofReal (W y)*C₀ p y)
    have hM : Continuous M :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hCF : Continuous F₀ := Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ((hSmooth 0).1.continuous.comp hM)))
    have hD (y : ℝ) (hy : |y|≤7/8) :
        D η y=F₀ y*(∑ p ∈ Finset.range (j+1), z^p*C₀ p y) :=
      hRows s hs θ.val η.val hθ hη ho y hy z j
    have hRow : (∫ y, f η y ∂ri)=∑ p ∈ Finset.range (j+1), z^p*J₀ p :=
      manuscript_actual_physical_central_row_exact (d-1) j (D η) F₀ C₀ W z hCF
        (fun p => (hC j p 0).continuous.comp hM) (hSmooth 0).2.continuous hSupp hW hD
    have hBound (p : ℕ) : ‖J₀ p‖≤B p*min 1 ((|t|⁻¹)^(j+d)) := by
      have hh := hJBound p s hs θ.val η.val hθ hη ho (-t) (neg_ne_zero.mpr ht₀)
      simpa only [abs_neg,J₀,F₀,C₀,M,z] using hh
    rw [hRow]
    exact manuscript_physical_central_finite_sum_decay d j t ht B hB J₀ hBound
  rw [hEq]
  have htP : 0<(Real.sqrt |t|)^d := pow_pos (Real.sqrt_pos.mpr hAbs) _
  have hB₀ : ∀ᵐ η ∂σ, ‖∫ y, f η y ∂ri‖≤L/(Real.sqrt |t|)^d :=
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
