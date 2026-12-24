module
public import TuranConvex.ManuscriptActualGeometricBUniformLipschitz
public import TuranConvex.ManuscriptActualMixedMomentFunctionalUniformLipschitz
public import TuranConvex.ManuscriptContinuousFiniteCoefficientsUniformSum
public import TuranConvex.ManuscriptActualPolynomialIntrinsicChartDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open MeasureTheory Metric Set
open scoped BigOperators

namespace TuranConvex

/-- The same actual finite centre pairing extends from true polynomial
test fields to the C¹ closure: for the original support limit this
closure is proved by the actual C¹ density theorem. -/
public theorem manuscript_actual_polynomial_centre_C1_closure
    (d r : ℕ) (P : MvPolynomial (Fin (d+1)) ℝ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→Fin (r+1)→ℝ)
    (hq : ∀ j,Continuous (fun θ=>q θ j))
    (H : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (J : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→EuclideanSpace ℝ (Fin (d+1)))
    (hH:Continuous H) (hJ:Continuous J) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let f := fun (U:MvPolynomial (Fin (d+1)) ℝ) (θ:S)=>MvPolynomial.eval θ.val.ofLp U
    let g := fun (U:MvPolynomial (Fin (d+1)) ℝ) (θ:S)=>compareShapeVariation_polynomialTangentGradient (d+1) U θ.val
    (∀ Q:MvPolynomial (Fin (d+1)) ℝ,
      manuscript_actual_mixed_moment_functional d r q (f Q)=
        manuscript_actual_C1_geometric_B d (f P) (f Q) (g P) (g Q)) →
    (∀ ε>0,∃ Q:MvPolynomial (Fin (d+1)) ℝ,
      ∀ θ:S, |f Q θ-H θ|≤ε ∧ ‖g Q θ-J θ‖≤ε) →
    manuscript_actual_mixed_moment_functional d r q H=
      manuscript_actual_C1_geometric_B d (f P) H (g P) J := by
  intro E S f g hPoly hDensity
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hFc (U:MvPolynomial (Fin (d+1)) ℝ) : Continuous (f U) :=
    (compareShapeVariation_euclideanPolynomial_contDiff (d+1) U).continuous.comp continuous_subtypeVal
  have hGc (U:MvPolynomial (Fin (d+1)) ℝ) : Continuous (g U) :=
    (compareShapeVariation_polynomialTangentGradient_properties (d+1) U).1.comp continuous_subtypeVal
  obtain ⟨Cq,hCq,hqb⟩ := manuscript_continuous_finite_coefficients_uniform_sum q hq
  have hqB (θ:S) (j:Fin (r+1)) : |q θ j|≤Cq := by
    have h := Finset.sum_erase_add Finset.univ (fun k:Fin (r+1)=>|q θ k|) (Finset.mem_univ j)
    have h₀ : 0≤∑ k∈Finset.univ.erase j,|q θ k| := Finset.sum_nonneg (fun k _=>abs_nonneg _)
    have hh := hqb θ
    linarith
  obtain ⟨C,hC,hLip⟩ := manuscript_actual_mixed_moment_functional_uniform_lipschitz d r q
    (fun j=>(hq j).measurable) Cq hCq hqB
  obtain ⟨B₀,hB₀⟩ := (isCompact_range (hFc P).abs).bddAbove
  obtain ⟨M₀,hM₀⟩ := (isCompact_range (hGc P).norm).bddAbove
  let B := max B₀ 0
  let M := max M₀ 0
  have hB : 0≤B := le_max_right _ _
  have hM : 0≤M := le_max_right _ _
  have hFb (θ:S) : |f P θ|≤B := (hB₀ ⟨θ,rfl⟩).trans (le_max_left _ _)
  have hGb (θ:S) : ‖g P θ‖≤M := (hM₀ ⟨θ,rfl⟩).trans (le_max_left _ _)
  let D : ℝ := d+1
  let Ctotal := C+D/2*M+2*D^2*B+1
  have hCt : 0<Ctotal := by dsimp only [Ctotal,D]; positivity
  by_contra hne
  let Δ := |manuscript_actual_mixed_moment_functional d r q H-
    manuscript_actual_C1_geometric_B d (f P) H (g P) J|
  have hΔ : 0<Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := Δ/(2*Ctotal)
  have hε : 0<ε := div_pos hΔ (mul_pos (by norm_num) hCt)
  obtain ⟨Q,hQ⟩ := hDensity ε hε
  have hL := hLip (f Q) H (hFc Q) hH ε hε.le (fun θ=>(hQ θ).1)
  have hB' := manuscript_actual_geometric_B_uniform_lipschitz d (f P) (f Q) H (g P) (g Q) J
    (hFc P) (hFc Q) hH (hGc P) (hGc Q) hJ B M ε ε hB hM hFb hGb
    (fun θ=>(hQ θ).1) (fun θ=>(hQ θ).2)
  rw [hPoly Q] at hL
  have hTri : Δ ≤
      |manuscript_actual_mixed_moment_functional d r q H-
        manuscript_actual_C1_geometric_B d (f P) (f Q) (g P) (g Q)|+
      |manuscript_actual_C1_geometric_B d (f P) (f Q) (g P) (g Q)-
        manuscript_actual_C1_geometric_B d (f P) H (g P) J| := abs_sub_le _ _ _
  rw [abs_sub_comm (manuscript_actual_mixed_moment_functional d r q H)] at hTri
  have hsum := add_le_add hL hB'
  have hh : Δ≤Ctotal*ε := by
    calc
      Δ ≤ _ := hTri
      _ ≤ C*ε+D/2*M*ε+2*D^2*B*ε := by
        simpa only [D,add_assoc] using hsum
      _ ≤ Ctotal*ε := by dsimp only [Ctotal]; nlinarith [hε.le]
  have hExact : Ctotal*ε=Δ/2 := by dsimp only [ε]; field_simp [hCt.ne']
  rw [hExact] at hh
  linarith

end TuranConvex
