module
public import TuranConvex.ManuscriptTaylorMonomialRecovery
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptBoxMonomialsIndependent
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace TuranConvex

private theorem finite_dimensional_continuous_L1_bound
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (L : E →ₗ[ℝ] (X → ℝ)) (hc : ∀ x, Continuous (L x))
    (hinj : Function.Injective L) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ∫ θ, |L x θ| ∂μ := by
  have hi (x : E) : Integrable (L x) μ :=
    (hc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLp (x : E) : MemLp (L x) 1 μ := memLp_one_iff_integrable.mpr (hi x)
  let A : E →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun x => (hLp x).toLp (L x)
      map_add' := by
        intro x y
        have hsum : L (x+y) = L x + L y := map_add L x y
        exact ((hLp (x+y)).toLp_congr ((hLp x).add (hLp y))
          (Filter.Eventually.of_forall fun θ => congrFun hsum θ)).trans
            ((hLp x).toLp_add (hLp y))
      map_smul' := by
        intro a x
        have hs : L (a • x) = a • L x := map_smul L a x
        exact ((hLp (a • x)).toLp_congr ((hLp x).const_smul a)
          (Filter.Eventually.of_forall fun θ => congrFun hs θ)).trans
            ((hLp x).toLp_const_smul a) }
  have hA : Function.Injective A := by
    intro x y h
    apply hinj
    apply (Continuous.ae_eq_iff_eq μ (hc x) (hc y)).mp
    exact (MemLp.toLp_eq_toLp_iff (hLp x) (hLp y)).mp h
  obtain ⟨C, hC, hAnti⟩ := (A.injective_iff_antilipschitz).mp hA
  refine ⟨(C : ℝ), hC, fun x => ?_⟩
  have hnorm : ‖A x‖ = ∫ θ, |L x θ| ∂μ := by
    change ‖(hLp x).toLp (L x)‖ = _
    rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm (hi x).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs] using
      (integral_norm_eq_lintegral_eNorm (hi x).aestronglyMeasurable).symm
  exact (ZeroHomClass.bound_of_antilipschitz A hAnti x).trans_eq (congrArg ((C : ℝ) * ·) hnorm)

private noncomputable def homSphereCoeffSpace (d N n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (ManuscriptTaylorBox d N)) where
  carrier := {c | ∀ α, manuscriptTaylorDegree α ≠ n → c.ofLp α = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb α hα
    change a.ofLp α + b.ofLp α = 0
    rw [ha α hα, hb α hα, add_zero]
  smul_mem' := by
    intro s a ha α hα
    change s * a.ofLp α = 0
    rw [ha α hα, mul_zero]

private noncomputable def homSphereEval {d N n : ℕ} :
    homSphereCoeffSpace d N n →ₗ[ℝ] (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) where
  toFun := fun c θ =>
    ∑ α, c.val.ofLp α * manuscriptTaylorMonomial α (θ : EuclideanSpace ℝ (Fin d))
  map_add' := by
    intro a b
    funext θ
    change (∑ α, (a.val.ofLp α + b.val.ofLp α) * manuscriptTaylorMonomial α θ.val) =
      (∑ α, a.val.ofLp α * manuscriptTaylorMonomial α θ.val) +
        ∑ α, b.val.ofLp α * manuscriptTaylorMonomial α θ.val
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a c
    funext θ
    change (∑ α, (a * c.val.ofLp α) * manuscriptTaylorMonomial α θ.val) =
      a * ∑ α, c.val.ofLp α * manuscriptTaylorMonomial α θ.val
    rw [Finset.mul_sum]
    simp only [mul_assoc]

private theorem homSphereEval_injective (d N n : ℕ) :
    Function.Injective (homSphereEval (d := d+1) (N := N) (n := n)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (d+1))
  intro a b hab
  let c := a-b
  have hc : homSphereEval c = 0 := by rw [show c = a-b from rfl, map_sub, hab, sub_self]
  let P : E → ℝ := fun x =>
    ∑ α, c.val.ofLp α * manuscriptTaylorMonomial α x
  have hP_sphere (x : sphere (0 : E) 1) : P x = 0 := congrFun hc x
  have hP_smul (s : ℝ) (x : E) : P (s • x) = s^n * P x := by
    change _ = s^n * ∑ α, c.val.ofLp α * manuscriptTaylorMonomial α x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    by_cases hα : manuscriptTaylorDegree α = n
    · have hmon : manuscriptTaylorMonomial α (s • x) =
          s^n * manuscriptTaylorMonomial α x := by
        have hcoord (i : Fin (d+1)) : (s • x).ofLp i = s * x.ofLp i := by
          have hi := congrFun (WithLp.ofLp_smul 2 s x) i
          exact hi.trans (smul_eq_mul s (x.ofLp i))
        have hsum : (∑ i, (α i).val) = n := hα
        simp only [manuscriptTaylorMonomial, hcoord, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, hsum]
      rw [hmon]
      ac_rfl
    · have hcoeff : c.val.ofLp α = 0 := c.property α hα
      simp only [hcoeff, zero_mul, mul_zero]
  have hP (x : E) : P x = 0 := by
    by_cases hx : x = 0
    · let u : E := EuclideanSpace.basisFun (Fin (d+1)) ℝ 0
      have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin (d+1)) ℝ).orthonormal.norm_eq_one 0
      simpa only [hx, zero_smul, hP_sphere ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, mul_zero] using
        hP_smul 0 u
    · let u : E := (‖x‖⁻¹ : ℝ) • x
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
      have hx' : ‖x‖ • u = x := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      rw [← hx', hP_smul, hP_sphere ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, mul_zero]
  have hcoeff :
      c.val.ofLp = 0 := by
    apply manuscript_box_monomials_independent c.val.ofLp 1 zero_lt_one
    intro x _
    exact hP (WithLp.toLp 2 x)
  have hc0 : c = 0 := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    simpa only [Submodule.coe_zero, WithLp.ofLp_zero] using hcoeff
  exact sub_eq_zero.mp hc0

/-- Actual Euclidean coordinate coefficient norm versus the L¹ norm of a
single homogeneous degree on the literal normalized polar sphere. -/
public theorem manuscript_taylor_homogeneous_sphere_coeff_norm (d N n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let ν := (volume : Measure E).toSphere
    let σ := (ν univ)⁻¹ • ν
    ∃ C : ℝ, 0 < C ∧
      ∀ c : EuclideanSpace ℝ (ManuscriptTaylorBox (d+1) N),
        (∀ α, manuscriptTaylorDegree α ≠ n → c.ofLp α = 0) →
        ‖c‖ ≤ C * ∫ θ, |∑ α, c.ofLp α * manuscriptTaylorMonomial α (θ : E)| ∂σ := by
  intro E ν σ
  have hν : ν univ ≠ 0 := by
    exact fun hn => (Measure.toSphere_ne_zero (volume : Measure E)) (Measure.measure_univ_eq_zero.mp hn)
  have hOpen : σ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul ν (ENNReal.inv_ne_zero.mpr (measure_ne_top ν univ))
  -- The same normalization really is a probability, not an unrelated
  -- unspecified sphere measure. Its nonzero mass is used explicitly.
  have hσ : σ univ = 1 := by
    change (((ν univ)⁻¹ : ℝ≥0∞) • ν) univ = 1
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν (measure_ne_top ν univ)]
  have hFin : IsFiniteMeasure σ := ⟨by rw [hσ]; exact ENNReal.one_lt_top⟩
  have hCont (c : homSphereCoeffSpace (d+1) N n) : Continuous (homSphereEval c) := by
    apply continuous_finsetSum _ fun α _ => continuous_const.mul ?_
    exact continuous_finsetProd _ fun i _ =>
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).pow (α i).val
  obtain ⟨C, hC, hbound⟩ :=
    @finite_dimensional_continuous_L1_bound (homSphereCoeffSpace (d+1) N n) (sphere (0 : E) 1)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      σ hFin hOpen homSphereEval hCont (homSphereEval_injective d N n)
  exact ⟨C, hC, fun c hc => hbound ⟨c,hc⟩⟩

end TuranConvex
