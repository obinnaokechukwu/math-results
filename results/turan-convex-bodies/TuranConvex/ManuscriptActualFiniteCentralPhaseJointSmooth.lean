module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFinitePolynomialNormalJointSmooth
import TuranConvex.ManuscriptPositiveSmoothFloor
import ManuscriptActualPolynomialAmbientQuadraticRemainder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators ContDiff
namespace TuranConvex

/-- Globally smooth extension of the literal central latitude phase.
It agrees on the interval |y|≤9/10, strictly wider than the true
central cutoff |y|≤7/8, so derivatives agree on its closed support. -/
public theorem manuscript_actual_finite_central_phase_joint_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let V := ℝ × E × E × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    ∃ Φ : V → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) ∧
      ∀ (s : ℝ) (θ η : E) (y : ℝ), |y|≤9/10 → (1/2:ℝ)≤h s θ →
        Φ (s,θ,η,y)=inner ℝ θ (X s (y • θ+Real.sqrt (1-y^2) • η))/h s θ := by
  intro E V p G Y X h
  let θ := fun v : V => v.2.1
  let η := fun v : V => v.2.2.1
  let y := fun v : V => v.2.2.2
  let H := fun v : V => manuscriptPositiveSmoothFloor (1/4) (h v.1 (θ v))
  let k := fun v : V => Real.sqrt (manuscriptPositiveSmoothFloor (1/16) (1-(y v)^2))
  let u := fun v : V => y v • θ v+k v • η v
  let Φ := fun v : V => inner ℝ (θ v) (X v.1 (u v))/H v
  obtain ⟨hPos,hEq,hFloor⟩ := manuscript_positive_smooth_floor_data (1/4)
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨hRootPos,hRootEq,hRoot⟩ := manuscript_positive_smooth_floor_data (1/16)
    (by norm_num : (0:ℝ)<1/16)
  refine ⟨Φ,?_,?_⟩
  · intro n
    have hθc : ContDiff ℝ n θ := contDiff_fst.comp contDiff_snd
    have hηc : ContDiff ℝ n η := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hy : ContDiff ℝ n y := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have hs : ContDiff ℝ n (fun v : V => v.1) := contDiff_fst
    have hp (j : Fin m) : ContDiff ℝ n (p j) :=
      manuscript_actual_polynomial_ambient_smooth d (P j) n
    have hSum : ContDiff ℝ n (fun v : V =>
        ∑ j : Fin m, v.1^(j.val+1)*p j (θ v)) :=
      ContDiff.sum (fun j _ => (hs.pow (j.val+1)).mul ((hp j).comp hθc))
    have hh : ContDiff ℝ n (fun v : V => h v.1 (θ v)) := by
      have hEq : (fun v : V => h v.1 (θ v)) = (fun _ : V => (1:ℝ)) +
          (fun v : V => ∑ j : Fin m, v.1^(j.val+1)*p j (θ v)) := by
        funext v
        rfl
      rw [hEq]
      exact (contDiff_const : ContDiff ℝ n (fun _ : V => (1:ℝ))).add hSum
    have hH : ContDiff ℝ n H := (hFloor n).comp hh
    have hk : ContDiff ℝ n k :=
      ((hRoot n).comp (contDiff_const.sub (hy.pow 2))).sqrt (fun v => (hRootPos _).ne')
    have hu : ContDiff ℝ n u := (hy.smul hθc).add (hk.smul hηc)
    have hX : ContDiff ℝ n (fun v : ℝ × E => X v.1 v.2) :=
      manuscript_actual_finite_polynomial_normal_joint_smooth d m P n
    exact (hθc.inner ℝ (hX.comp (hs.prodMk hu))).div hH (fun v => (hPos _).ne')
  · intro s θ₀ η₀ y₀ hy₀ hH₀
    have hY : y₀^2≤(9/10:ℝ)^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg y₀) hy₀ 2
      rwa [sq_abs] at hh
    have hH : H (s,θ₀,η₀,y₀)=h s θ₀ := hEq _ (by linarith only [hH₀])
    have hk : k (s,θ₀,η₀,y₀)=Real.sqrt (1-y₀^2) := by
      change Real.sqrt (manuscriptPositiveSmoothFloor (1/16) (1-y₀^2))=_
      rw [hRootEq _ (by nlinarith only [hY])]
    change inner ℝ θ₀ (X s (y₀ • θ₀+k (s,θ₀,η₀,y₀) • η₀))/H (s,θ₀,η₀,y₀)=_
    rw [hH,hk]

end TuranConvex
