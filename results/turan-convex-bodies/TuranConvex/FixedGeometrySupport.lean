module

public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped Pointwise RealInnerProductSpace

namespace TuranConvex.FixedGeometrySupport

/-! Literal coefficient closures for the fixed center set; the original donor
modules and their objects are left unchanged. -/

@[expose] noncomputable def charEval {d : ℕ} (ξ : Ambient d) : (Ambient d →₀ ℂ) →+ ℂ :=
  Finsupp.liftAddHom (fun v ↦ AddMonoidHom.mulRight (Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ))))

private theorem charEval_single {d : ℕ} (v ξ : Ambient d) (b : ℂ) :
    charEval ξ (Finsupp.single v b) = b * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)) :=
  Finsupp.liftAddHom_apply_single _ _ _

@[expose] def Represents {d : ℕ} (U : Set (Ambient d)) (c : ℝ) (F : Ambient d → ℝ) : Prop :=
  ∃ q : Ambient d →₀ ℂ, (∀ v ∉ U, q v = 0) ∧ q 0 = (c : ℂ) ∧ ∀ ξ, charEval ξ q = (F ξ : ℂ)

theorem represents_add {d : ℕ} {U : Set (Ambient d)} {a b : ℝ} {F G : Ambient d → ℝ}
    (hf : Represents U a F) (hg : Represents U b G) :
    Represents U (a+b) (fun ξ ↦ F ξ + G ξ) := by
  obtain ⟨q,hq,cq,eq⟩ := hf
  obtain ⟨p,hp,cp,ep⟩ := hg
  exact ⟨q+p, (fun v hv ↦ by simp [hq v hv,hp v hv]), by simp [cq,cp],
    fun ξ ↦ by simp [map_add,eq,ep]⟩

theorem represents_sum_zero {d : ℕ} {ι : Type} (s : Finset ι) (U : Set (Ambient d))
    (F : ι → Ambient d → ℝ) (h : ∀ i ∈ s, Represents U 0 (F i)) :
    Represents U 0 (fun ξ ↦ ∑ i ∈ s, F i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    simpa [hi] using represents_add (h i (by simp))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem represents_const {d : ℕ} {U : Set (Ambient d)} (hU : 0 ∈ U) (c : ℝ) :
    Represents U c (fun _ ↦ c) := by
  classical
  refine ⟨Finsupp.single 0 (c:ℂ), fun v hv ↦ Finsupp.single_eq_of_ne (fun h ↦ hv (h ▸ hU)), by simp, ?_⟩
  intro ξ
  simp [charEval_single]

theorem represents_cos {d : ℕ} {U : Set (Ambient d)} {v : Ambient d}
    (hv : v ∈ U) (hn : -v ∈ U) (hne : v ≠ 0) (t b : ℝ) :
    Represents U 0 (fun ξ ↦ b * Real.cos (inner ℝ v ξ + t)) := by
  classical
  let u : ℂ := (b:ℂ)/2 * Complex.exp (-(t:ℂ)*Complex.I)
  let w : ℂ := (b:ℂ)/2 * Complex.exp ((t:ℂ)*Complex.I)
  refine ⟨Finsupp.single v u + Finsupp.single (-v) w, ?_, ?_, ?_⟩
  · intro x hx
    simp [Finsupp.single_eq_of_ne (show x ≠ v from fun he ↦ hx (he ▸ hv)),
      Finsupp.single_eq_of_ne (show x ≠ -v from fun he ↦ hx (he ▸ hn))]
  · simp [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_of_ne (neg_ne_zero.mpr hne).symm]
  · intro ξ
    rw [map_add, charEval_single, charEval_single, inner_neg_left]
    simp only [u,w,mul_assoc, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_add,Complex.ofReal_neg]
    have e := Complex.two_cos ((inner ℝ v ξ : ℂ)+(t:ℂ))
    rw [show -(t:ℂ)*Complex.I + -Complex.I*(inner ℝ v ξ : ℂ) =
        -((inner ℝ v ξ : ℂ)+(t:ℂ))*Complex.I by ring,
        show (t:ℂ)*Complex.I + -Complex.I*(-(inner ℝ v ξ : ℂ)) =
        ((inner ℝ v ξ : ℂ)+(t:ℂ))*Complex.I by ring]
    linear_combination -(b:ℂ)/2 * e

private noncomputable def starValue (x : Ambient 2) : ℝ :=
  |x 1| + (x 0)^2 + |x 0| + max 0 (|x 0|-1/4)

private theorem starValue_cont : Continuous starValue := by
  have h₀ := (EuclideanSpace.proj 0 : Ambient 2 →L[ℝ] ℝ).continuous
  have h₁ := (EuclideanSpace.proj 1 : Ambient 2 →L[ℝ] ℝ).continuous
  exact ((h₁.abs.add (h₀.pow 2)).add h₀.abs).add (continuous_const.max (h₀.abs.sub continuous_const))

private theorem star_interior_of_lt {x : Ambient 2} (hx : starValue x < 1) : x ∈ interior planarStarBody :=
  interior_maximal (t := {x | starValue x < 1}) (s := planarStarBody) (fun x h ↦ show starValue x ≤ 1 from le_of_lt (show starValue x < 1 from h))
    (isOpen_lt starValue_cont continuous_const) hx

private theorem star_mid_interior_aux {x : Ambient 2} (hx : starValue ((1/2 : ℝ) • x) < 1) :
    x ∈ interior ((2 : ℝ) • planarStarBody) := by
  rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨(1/2 : ℝ) • x, star_interior_of_lt hx, ?_⟩
  change (2:ℝ) • (1/2:ℝ) • x = x
  rw [smul_smul]; norm_num

/-- The literal open sublevel at the half point lies inside the doubled star body. -/
theorem star_mid_interior {x : Ambient 2}
    (hx : let y := (1/2 : ℝ) • x; |y 1|+(y 0)^2+|y 0|+max 0 (|y 0|-1/4) < 1) :
    x ∈ interior ((2 : ℝ) • planarStarBody) :=
  star_mid_interior_aux hx

end TuranConvex.FixedGeometrySupport
