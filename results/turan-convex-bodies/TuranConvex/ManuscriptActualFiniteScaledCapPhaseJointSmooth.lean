module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFiniteNormalizedCapPhaseDefect
import TuranConvex.ManuscriptActualJointLatitudePolynomialEvalContDiff
import TuranConvex.ManuscriptPositiveSmoothFloor
import ManuscriptActualPolynomialAmbientQuadraticRemainder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators ContDiff
namespace TuranConvex

/-- A genuine jointly smooth extension of the actual scaled cap phase,
including R=0. The denominator and square root are regularized only
away from the real cap support, where they are exact by the original
height and radius bounds. The fixed all-angle quotient is retained. -/
public theorem manuscript_actual_finite_scaled_cap_phase_joint_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ)
    (he : ∀ j (z : Fin d → ℝ), MvPolynomial.eval (fun i => -z i) (P j)=MvPolynomial.eval z (P j))
    (ε : ℝ) (hε : |ε|=1) :
    let E := EuclideanSpace ℝ (Fin d)
    let V := ℝ × E × E × ℝ × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    ∃ Φ : V → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) ∧
      ∀ (s : ℝ) (θ η : E) (R w : ℝ),
        ‖θ‖=1 → inner ℝ θ η=0 → |R*w|≤4/5 → (1/2:ℝ)≤h s θ →
        let z := R*w
        let u := (ε*Real.sqrt (1-z^2)) • θ+z • η
        inner ℝ θ (X s u)/h s θ=ε+R^2*Φ (s,θ,η,R,w) := by
  classical
  intro E V p G Y X h
  obtain ⟨B,hB⟩ := manuscript_actual_finite_normalized_cap_phase_defect d m P he
  let a := fun v : V => v.2.2.2.2
  let ρ := fun v : V => v.2.2.2.1 * a v
  let θ := fun v : V => v.2.1
  let η := fun v : V => v.2.2.1
  let H := fun v : V => manuscriptPositiveSmoothFloor (1/4) (h v.1 (θ v))
  let k := fun v : V => Real.sqrt (manuscriptPositiveSmoothFloor (1/8) (1-(ρ v)^2))
  let vals := fun (v : V) (i : Bool × Fin d) => if i.1 then (η v).ofLp i.2 else (θ v).ofLp i.2
  let b := fun j (v : V) => ((B j).map
    ((Polynomial.evalRingHom (ε*k v)).comp (Polynomial.mapRingHom (MvPolynomial.eval (vals v))))).eval
      (ρ v)
  let T := fun v : V => ∑ j : Fin m, v.1^(j.val+1)*b j v
  let Φ := fun v : V => (a v)^2*((-ε/(1+k v))+(T v)/(H v))
  obtain ⟨hFloorPos,hFloorEq,hFloor⟩ := manuscript_positive_smooth_floor_data (1/4)
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨hRootPos,hRootEq,hRoot⟩ := manuscript_positive_smooth_floor_data (1/8)
    (by norm_num : (0:ℝ)<1/8)
  refine ⟨Φ,?_,?_⟩
  · intro n
    have ha : ContDiff ℝ n a :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hR : ContDiff ℝ n (fun v : V => v.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hρ : ContDiff ℝ n ρ := hR.mul ha
    have hθc : ContDiff ℝ n θ := contDiff_fst.comp contDiff_snd
    have hηc : ContDiff ℝ n η := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hP (j : Fin m) : ContDiff ℝ n (p j) :=
      manuscript_actual_polynomial_ambient_smooth d (P j) n
    have hCoord (j : Fin d) : ContDiff ℝ n (fun x : E => x.ofLp j) := by
      simpa only [MvPolynomial.eval_X] using
        manuscript_actual_polynomial_ambient_smooth d (MvPolynomial.X j) n
    have hVals (i : Bool × Fin d) : ContDiff ℝ n (fun v => vals v i) := by
      obtain ⟨i,j⟩ := i
      cases i
      · exact (hCoord j).comp hθc
      · exact (hCoord j).comp hηc
    have hh : ContDiff ℝ n (fun v : V => h v.1 (θ v)) :=
      contDiff_const.add (ContDiff.sum (fun j _ => (contDiff_fst.pow (j.val+1)).mul ((hP j).comp hθc)))
    have hH : ContDiff ℝ n H := (hFloor n).comp hh
    have hk : ContDiff ℝ n k :=
      ((hRoot n).comp (contDiff_const.sub (hρ.pow 2))).sqrt
        (fun v => (hRootPos (1-(ρ v)^2)).ne')
    have hb (j : Fin m) : ContDiff ℝ n (b j) :=
      manuscript_actual_joint_latitude_polynomial_eval_contDiff n vals
        (fun v => ε*k v) ρ hVals (contDiff_const.mul hk) hρ (B j)
    have hT : ContDiff ℝ n T :=
      ContDiff.sum (fun j _ => (contDiff_fst.pow (j.val+1)).mul (hb j))
    have hkPos (v : V) : 0<k v := Real.sqrt_pos.mpr (hRootPos _)
    exact (ha.pow 2).mul
      ((contDiff_const.div (contDiff_const.add hk)
        (fun v => (add_pos zero_lt_one (hkPos v)).ne')).add
        (hT.div hH (fun v => (hFloorPos _).ne')))
  · intro s th et R w hθ hη hR hHeight r u
    let v : V := (s,th,et,R,w)
    have hH : H v=h s th := hFloorEq _ (by linarith only [hHeight])
    have hz : ρ v=r := rfl
    have hR₂ : (ρ v)^2≤(4/5:ℝ)^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg r) hR 2
      simpa only [hz,sq_abs] using hh
    have hk : k v=Real.sqrt (1-r^2) := by
      change Real.sqrt (manuscriptPositiveSmoothFloor (1/8) (1-(ρ v)^2))=_
      rw [hRootEq _ (by nlinarith only [hR₂]),hz]
    have h0 : 0<h s th := (show (0:ℝ)<1/2 by norm_num).trans_le hHeight
    have hr₁ : |R*w|≤1 := hR.trans (by norm_num)
    have hEq := hB th et hθ hη s ε R w hε hr₁ h0.ne'
    have hT : T v=(∑ j : Fin m, s^(j.val+1)*
        (((B j).map ((Polynomial.evalRingHom (ε*Real.sqrt (1-r^2))).comp
          (Polynomial.mapRingHom (MvPolynomial.eval (vals v))))).eval r)) := by
      simp only [T,b,hk,hz]
      rw [show v.1 = s from rfl]
    change _=ε+R^2*Φ v
    change _=ε+R^2*((a v)^2*((-ε/(1+k v))+(T v)/(H v)))
    rw [hH,hT,hk,show a v=w from rfl]
    exact hEq

end TuranConvex
