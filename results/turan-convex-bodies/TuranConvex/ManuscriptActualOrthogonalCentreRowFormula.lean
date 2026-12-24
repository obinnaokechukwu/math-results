module
public import TuranConvex.ManuscriptActualCentreSphericalMomentRatio
public import TuranConvex.RadialOrthogonalCentreRowFormula
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Exact angular row of the actual finite moment functional for one
radial boundary-normalized, mean-zero component. The actual spherical c
and normalized ball M₀ are literal, not assumed independent constants. -/
public theorem manuscript_actual_orthogonal_centre_row_formula
    (d r : ℕ) (q : Fin (r+1) → ℝ)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hSum : (∑ j,q j)=1)
    (hOrth : (∑ j,q j*(((d+1:ℝ)/2)/((d+1:ℝ)/2+(j.val:ℝ))))=0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let c := fun j : ℕ => ∫ ω:S,(inner ℝ (e:E) (ω:E))^(2*j) ∂σ
    let W := fun (θ:S) (j:ℕ) (ω:S) => (inner ℝ (θ:E) (ω:E))^(2*j)
    let M₀ := fun (θ:S) (j:ℕ) => ((d+1:ℝ)/(d+1+(2*j:ℕ):ℝ)) *
      ∫ ω:S,W θ j ω ∂σ
    let M₁ := fun (θ:S) (j:ℕ) => (d+1:ℝ)*(∫ ω:S,W θ j ω*g ω ∂σ) -
      M₀ θ j*((d+1:ℝ)*(∫ ω:S,g ω ∂σ)+((2*j:ℕ):ℝ)*g θ)
    ∀ θ:S, (∑ j:Fin (r+1),(q j/c j.val)*M₁ θ j.val) =
      (d+1:ℝ)*((∑ j:Fin (r+1),(q j/c j.val)*(∫ ω:S,W θ j.val ω*g ω ∂σ))-g θ) := by
  intro E S μ σ e c W M₀ M₁ θ
  let lam : ℝ := (d+1:ℝ)/2
  have hlam : 0<lam := by dsimp only [lam]; positivity
  let M := fun j : Fin (r+1) => lam/(lam+(j.val:ℝ))
  let I := fun j : Fin (r+1) => ∫ ω:S,W θ j.val ω*g ω ∂σ
  have hc (j : Fin (r+1)) : c j.val ≠ 0 := by
    exact (manuscript_actual_centre_spherical_moment_ratio d j.val e).1.ne'
  have hM (j : Fin (r+1)) : M₀ θ j.val = c j.val*M j := by
    have h := ((manuscript_actual_centre_spherical_moment_ratio d j.val e).2 θ).2
    change M₀ θ j.val / c j.val = M j at h
    have he := (div_eq_iff (hc j)).mp h
    rw [he,mul_comm]
  have hD : 2*lam=(d+1:ℝ) := by dsimp only [lam]; ring
  have hM1 (j : Fin (r+1)) : M₁ θ j.val =
      2*lam*I j-c j.val*M j*(2*lam*(∫ ω:S,g ω ∂σ)+2*(j.val:ℝ)*g θ) := by
    change (d+1:ℝ)*I j-M₀ θ j.val*((d+1:ℝ)*(∫ ω:S,g ω ∂σ)+((2*j.val:ℕ):ℝ)*g θ)=_
    rw [hM j,hD,Nat.cast_mul,Nat.cast_ofNat]
  change (∑ j:Fin (r+1),(q j/c j.val)*M₁ θ j.val) =
    (d+1:ℝ)*((∑ j:Fin (r+1),(q j/c j.val)*I j)-g θ)
  simp_rw [hM1]
  rw [← hD]
  exact radial_orthogonal_centre_row_formula r lam hlam q (fun j => c j.val) I hc
    (∫ ω:S,g ω ∂σ) (g θ) hSum hOrth

end TuranConvex
