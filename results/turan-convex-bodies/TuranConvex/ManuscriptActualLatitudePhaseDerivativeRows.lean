module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TuranConvex.ManuscriptActualLatitudeTwoFrame
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TuranConvex

private theorem latitudeRootDeriv (x : ℝ) (hx : 0 < 1-x^2) :
    HasDerivAt (fun a : ℝ => Real.sqrt (1-a^2)) (-x/Real.sqrt (1-x^2)) x := by
  let K := Real.sqrt (1-x^2)
  have hBase : HasDerivAt (fun a : ℝ => 1-a^2) (-2*x) x := by
    have hh := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_pow 2 x)
    have he : (0:ℝ)-(2:ℕ)*x^(2-1) = -2*x := by norm_num [neg_mul]
    rwa [he] at hh
  have hD := hBase.sqrt hx.ne'
  change HasDerivAt _ ((-2*x)/(2*K)) x at hD
  have he : (-2*x)/(2*K)=-x/K := by field_simp [(Real.sqrt_pos.mpr hx).ne']
  rwa [he] at hD

/-- Exact cap derivative on either physical hemisphere. The lower
bound is paid by the true radial tangent, normalized to a unit
vector, and actual normal preservation and coercivity of D X. -/
public theorem manuscript_actual_latitude_cap_phase_derivative_row
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E → E) (θ η : E) (hθ : ‖θ‖=1) (hη : ‖η‖=1) (ho : inner ℝ θ η=0)
    (ε r H : ℝ) (hε : |ε|=1) (hr : 0 < r) (hr₁ : r < 1)
    (hH : 0 < H) (hH₂ : H ≤ 2) (A : E →L[ℝ] E) :
    let k := fun a : ℝ => Real.sqrt (1-a^2)
    let u := fun a : ℝ => (ε*k a) • θ+a • η
    let w := r • θ+(-(ε*k r)) • η
    HasFDerivAt X A (u r) →
    inner ℝ (u r) (A w)=0 →
    (1/2) ≤ inner ℝ w (A w) →
    let d := ((-ε/k r)*r*inner ℝ w (A w))/H
    HasDerivAt (fun a : ℝ => inner ℝ θ (X (u a))/H) d r ∧ r/4 ≤ |d| := by
  intro k u w hX hNormal hM d
  let K := k r
  have hBase : 0<1-r^2 := by
    have hh := mul_pos (sub_pos.mpr hr₁) (add_pos_of_pos_of_nonneg zero_lt_one hr.le)
    nlinarith only [hh]
  have hk : 0<K := Real.sqrt_pos.mpr hBase
  have hk₁ : K≤1 := by
    by_contra! hh
    have hSq := (sq_lt_sq₀ (show 0≤(1:ℝ) from zero_le_one) hk.le).mpr hh
    nlinarith only [hSq,Real.sq_sqrt hBase.le,sq_nonneg r]
  have hε₂ : ε^2=1 := by rw [← sq_abs,hε,one_pow]
  have hab : (ε*K)^2+r^2=1 := by rw [mul_pow,hε₂,one_mul,show K^2=1-r^2 from Real.sq_sqrt hBase.le]; ring
  have hF := manuscript_actual_latitude_two_frame θ η hθ hη ho (ε*K) r hab
  have hθE : inner ℝ θ (A w)=r*inner ℝ w (A w) := by
    have hAx : θ=(ε*K) • u r+r • w := hF.2.2.2
    calc
      _ = inner ℝ ((ε*K) • u r+r • w) (A w) := congrArg (fun z => inner ℝ z (A w)) hAx
      _ = _ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hNormal,mul_zero,zero_add]
  have huD : HasDerivAt u ((-ε/K) • w) r := by
    have h₁ := ((latitudeRootDeriv r hBase).const_mul ε).smul_const θ
    have h₂ := (hasDerivAt_id r).smul_const η
    have hEq : (ε*(-r/K)) • θ+(1:ℝ) • η=(-ε/K) • w := by
      change _=(-ε/K) • (r • θ+(-(ε*K)) • η)
      rw [smul_add,smul_smul,smul_smul]
      have hc : ε*(-r/K) = (-ε/K)*r := by ring
      have hd : (-ε/K)*(-(ε*K)) = 1 := by
        calc
          _ = ε^2*(K/K) := by ring
          _ = _ := by rw [hε₂,div_self hk.ne',one_mul]
      rw [hc,hd]
    rw [← hEq]
    exact h₁.add h₂
  have hXD : HasDerivAt (fun t => X (u t)) (A ((-ε/K) • w)) r := hX.comp_hasDerivAt r huD
  have hD := (((innerSL ℝ θ).hasFDerivAt).comp_hasDerivAt r hXD).div_const H
  change HasDerivAt (fun x => inner ℝ θ (X (u x))/H) (inner ℝ θ (A ((-ε/K) • w))/H) r at hD
  rw [map_smul,real_inner_smul_right,hθE] at hD
  refine ⟨?_,?_⟩
  · have he : (-ε/K)*(r*inner ℝ w (A w))/H=d := by dsimp [d,K]; ring
    rwa [he] at hD
  · change r/4≤ |((-ε/K)*r*inner ℝ w (A w))/H|
    have hEN : 0 ≤ inner ℝ w (A w) := (show 0≤(1/2:ℝ) by norm_num).trans hM
    rw [abs_div,abs_mul,abs_mul,abs_div,abs_neg,hε,abs_of_pos hk,abs_of_pos hr,
      abs_of_nonneg hEN,abs_of_pos hH]
    have hDen : 2*H*K≤4 := by
      calc
        _ ≤ (2*H)*1 := mul_le_mul_of_nonneg_left hk₁ (mul_nonneg zero_le_two hH.le)
        _ ≤ _ := by linarith only [hH₂]
    calc
      r/4 ≤ r/(2*H*K) := (le_div_iff₀ (mul_pos (mul_pos zero_lt_two hH) hk)).mpr (by
        have hh := mul_le_mul_of_nonneg_left hDen (show 0≤r/4 from div_nonneg hr.le (by norm_num))
        linarith only [hh])
      _ = (((1/K)*r)*(1/2))/H := by field_simp [hk.ne',hH.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM (mul_nonneg (one_div_nonneg.mpr hk.le) hr.le)) hH.le

/-- The literal Cartesian latitude has bounded derivative away from
zero wherever |y|<1. The same true tangent coercivity works all the
way through the equator (not from one signed-cap inverse). -/
public theorem manuscript_actual_latitude_central_phase_derivative_row
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E → E) (θ η : E) (hθ : ‖θ‖=1) (hη : ‖η‖=1) (ho : inner ℝ θ η=0)
    (y H : ℝ) (hy : |y|<1) (hH : 0 < H) (hH₂ : H ≤ 2) (A : E →L[ℝ] E) :
    let k := fun a : ℝ => Real.sqrt (1-a^2)
    let u := fun a : ℝ => a • θ+k a • η
    let w := k y • θ+(-y) • η
    HasFDerivAt X A (u y) →
    inner ℝ (u y) (A w)=0 →
    (1/2) ≤ inner ℝ w (A w) →
    let d := inner ℝ w (A w)/H
    HasDerivAt (fun a : ℝ => inner ℝ θ (X (u a))/H) d y ∧ 1/4 ≤ d := by
  intro k u w hX hNormal hM d
  let K := k y
  have hBase : 0<1-y^2 := by
    have hi := (sq_lt_sq₀ (abs_nonneg y) zero_le_one).mpr hy
    rw [sq_abs,one_pow] at hi
    exact sub_pos.mpr hi
  have hk : 0<K := Real.sqrt_pos.mpr hBase
  have hab : y^2+K^2=1 := by rw [show K^2=1-y^2 from Real.sq_sqrt hBase.le]; ring
  have hF := manuscript_actual_latitude_two_frame θ η hθ hη ho y K hab
  have hθE : inner ℝ θ (A w)=K*inner ℝ w (A w) := by
    have hAx : θ=y • u y+K • w := hF.2.2.2
    calc
      _ = inner ℝ (y • u y+K • w) (A w) := congrArg (fun z => inner ℝ z (A w)) hAx
      _ = _ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hNormal,mul_zero,zero_add]
  have huD : HasDerivAt u (K⁻¹ • w) y := by
    have h₁ := (hasDerivAt_id y).smul_const θ
    have h₂ := (latitudeRootDeriv y hBase).smul_const η
    have hEq : (1:ℝ) • θ+(-y/K) • η=K⁻¹ • w := by
      change _=K⁻¹ • (K • θ+(-y) • η)
      rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hk.ne']
      rw [div_eq_mul_inv,mul_comm (-y)]
    rw [← hEq]
    exact h₁.add h₂
  have hXD : HasDerivAt (fun t => X (u t)) (A (K⁻¹ • w)) y := hX.comp_hasDerivAt y huD
  have hD := (((innerSL ℝ θ).hasFDerivAt).comp_hasDerivAt y hXD).div_const H
  change HasDerivAt (fun x => inner ℝ θ (X (u x))/H) (inner ℝ θ (A (K⁻¹ • w))/H) y at hD
  rw [map_smul,real_inner_smul_right,hθE,← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] at hD
  refine ⟨hD,?_⟩
  change (1:ℝ)/4 ≤ inner ℝ w (A w)/H
  apply (le_div_iff₀ hH).mpr
  linarith only [hM,hH₂]

end TuranConvex
