module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualFinitePolynomialStarMap
import TuranConvex.ManuscriptActualFinitePolynomialGaugeDerivative
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators Topology
namespace TuranConvex

/-- The actual finite polynomial body's compact convex gauge geometry on
one signed interval, including the precise directional height bound. -/
public theorem manuscript_actual_finite_polynomial_cutoff_flux_gauge_geometry
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let T := fun (s : ℝ) (x : E) => ‖x‖ • X s (‖x‖⁻¹ • x)
    ∃ δ>0, ∀ s : ℝ, |s|<δ →
      IsCompact (K s) ∧ Convex ℝ (K s) ∧ K s ∈ 𝓝 (0:E) ∧
      Function.Surjective (T s) ∧ T s 0=0 ∧
      (∀ x : E, gauge (K s) (T s x)=‖x‖) ∧
      (∀ w : E, ‖w‖=1 → (1/2:ℝ)≤h s w) ∧
      (∀ x : E, x ≠ 0 →
        let u := ‖x‖⁻¹ • x
        HasFDerivAt (gauge (K s)) ((h s u)⁻¹ • innerSL ℝ u) (T s x)) := by
  intro E S p G Y h X K T
  obtain ⟨δB,hδB,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  obtain ⟨δT,hδT,hStar⟩ := manuscript_actual_finite_polynomial_star_map d m P he
  obtain ⟨δG,hδG,hGauge⟩ := manuscript_actual_finite_polynomial_gauge_derivative d m P he
  let δ := min δB (min δT δG)
  have hδ : 0<δ := lt_min hδB (lt_min hδT hδG)
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have hsB := hs.trans_le (min_le_left δB (min δT δG))
  have hsRest := hs.trans_le (min_le_right δB (min δT δG))
  have hsT := hsRest.trans_le (min_le_left δT δG)
  have hsG := hsRest.trans_le (min_le_right δT δG)
  obtain ⟨hKC,hKV,_,_,hHalf,_,_,_,_⟩ := hBody s hsB
  obtain ⟨_,hBij,h₀,hGaugeEq,_⟩ := hStar s hsT
  have hNhd : K s ∈ 𝓝 (0:E) :=
    Filter.mem_of_superset (closedBall_mem_nhds (0:E) (by norm_num : 0<(1/2:ℝ))) hHalf
  have hH (w : E) (hw : ‖w‖=1) : (1/2:ℝ)≤h s w := by
    let u : S := ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩
    have hm : (1/2:ℝ) • w ∈ K s := by
      apply hHalf
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ)<1/2),hw,mul_one]
    have hh : inner ℝ ((1/2:ℝ) • w) w≤h s w := hm u
    simpa only [real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] using hh
  exact ⟨hKC,hKV,hNhd,hBij.2,h₀,hGaugeEq,hH,fun x hx => (hGauge s hsG x hx).2⟩

end TuranConvex
