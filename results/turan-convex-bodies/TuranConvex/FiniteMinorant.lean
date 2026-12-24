module
public import TuranConvex.Interface
import all TuranConvex.Interface
public import TuranConvex.Determinant
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public section
open scoped Pointwise RealInnerProductSpace
namespace TuranConvex

/-- The all-phase minorization, not just the two distinguished diagonal terms. -/
theorem determinantMinorant_le_model_sq {d n : ℕ} (p : Fin n → Ambient d) (a η : Fin n → ℝ)
    (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁) (ξ : Ambient d) :
    determinantMinorant p a η i₀ i₁ ξ ≤ (determinantModel p a η ξ)^2 := by
  classical
  let b i := a i * Real.cos (determinantPhase p η i ξ)
  have hd : (∑ i, b i)^2 =
      (∑ i, ∑ j ∈ Finset.univ.erase i, b i * b j) + ∑ i, (b i)^2 := by
    rw [sq, Fintype.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [sq]
  have h01 : (b i₀)^2 + (b i₁)^2 ≤ ∑ i, (b i)^2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ (b j)^2) (Finset.mem_univ i₁)]
    apply add_le_add_left
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (by simpa using hne)
  have hp := weighted_determinant_le (a i₀) (a i₁) (determinantPhase p η i₀ ξ) (determinantPhase p η i₁ ξ)
  change _ + _ ≤ (∑ i, b i)^2
  rw [hd]
  have hpay : min ((a i₀)^2) ((a i₁)^2)/2 * (Real.sin (determinantPhase p η i₀ ξ - determinantPhase p η i₁ ξ))^2 ≤ (b i₀)^2 + (b i₁)^2 := by simpa only [b,mul_pow] using hp
  exact add_le_add_right (hpay.trans h01) _


private noncomputable def charEval {d : ℕ} (ξ : Ambient d) : (Ambient d →₀ ℂ) →+ ℂ :=
  Finsupp.liftAddHom (fun v ↦ AddMonoidHom.mulRight (Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ))))

private theorem charEval_single {d : ℕ} (v ξ : Ambient d) (b : ℂ) :
    charEval ξ (Finsupp.single v b) = b * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)) :=
  Finsupp.liftAddHom_apply_single _ _ _

private def Represents {d : ℕ} (U : Set (Ambient d)) (c : ℝ) (F : Ambient d → ℝ) : Prop :=
  ∃ q : Ambient d →₀ ℂ, (∀ v ∉ U, q v = 0) ∧ q 0 = (c : ℂ) ∧ ∀ ξ, charEval ξ q = (F ξ : ℂ)

private theorem represents_add {d : ℕ} {U : Set (Ambient d)} {a b : ℝ} {F G : Ambient d → ℝ}
    (hf : Represents U a F) (hg : Represents U b G) :
    Represents U (a+b) (fun ξ ↦ F ξ + G ξ) := by
  obtain ⟨q,hq,cq,eq⟩ := hf
  obtain ⟨p,hp,cp,ep⟩ := hg
  exact ⟨q+p, (fun v hv ↦ by simp [hq v hv,hp v hv]), by simp [cq,cp],
    fun ξ ↦ by simp [map_add,eq,ep]⟩

private theorem represents_sum_zero {d : ℕ} {ι : Type} (s : Finset ι) (U : Set (Ambient d))
    (F : ι → Ambient d → ℝ) (h : ∀ i ∈ s, Represents U 0 (F i)) :
    Represents U 0 (fun ξ ↦ ∑ i ∈ s, F i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    simpa [hi] using represents_add (h i (by simp))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

private theorem represents_const {d : ℕ} {U : Set (Ambient d)} (hU : 0 ∈ U) (c : ℝ) :
    Represents U c (fun _ ↦ c) := by
  classical
  refine ⟨Finsupp.single 0 (c:ℂ), fun v hv ↦ Finsupp.single_eq_of_ne (fun h ↦ hv (h ▸ hU)), by simp, ?_⟩
  intro ξ
  simp [charEval_single]

private theorem represents_cos {d : ℕ} {U : Set (Ambient d)} {v : Ambient d}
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

/-- A finitely supported coefficient function, with exact constant and interior support even when
nonzero mixed frequencies coincide. Boundary membership itself is not needed for this implication. -/
theorem determinantMinorant_finite_spectrum {d n : ℕ} (K : SymmetricBody d)
    (p : Fin n → Ambient d) (a η : Fin n → ℝ) (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁)
    (ha₀ : a i₀ ≠ 0) (ha₁ : a i₁ ≠ 0)
    (hsep : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j)
    (hmix : ∀ i j, i ≠ j →
      p i + p j ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient d))) ∧
      p i - p j ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient d))))
    (hshort : p i₀ - p i₁ ∈ interior (K.1 : Set (Ambient d))) :
    ∃ q : Ambient d →₀ ℂ,
      (↑q.support : Set (Ambient d)) ⊆ interior ((2 : ℝ) • (K.1 : Set (Ambient d))) ∧
      q 0 = ((min ((a i₀)^2) ((a i₁)^2) / 4 : ℝ) : ℂ) ∧ 0 < (q 0).re ∧
      ∀ ξ, (determinantMinorant p a η i₀ i₁ ξ : ℂ) =
        q.sum (fun v b ↦ b * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ))) := by
  classical
  let U := interior ((2 : ℝ) • (K.1 : Set (Ambient d)))
  let γ := min ((a i₀)^2) ((a i₁)^2) / 2
  let T i ξ := determinantPhase p η i ξ
  have hkneg {v : Ambient d} (hv : v ∈ interior (K.1 : Set (Ambient d))) :
      -v ∈ interior (K.1 : Set (Ambient d)) := by
    apply interior_maximal (t := (fun v : Ambient d ↦ -v) ⁻¹' interior (K.1 : Set (Ambient d)))
      (s := (K.1 : Set (Ambient d))) ?_ (isOpen_interior.preimage continuous_neg)
    · simpa using hv
    · intro x hx
      simpa using K.2.1 (-x) (interior_subset hx)
  have hUd : U = (2 : ℝ) • interior (K.1 : Set (Ambient d)) := interior_smul₀ (by norm_num) _
  have hneg {v} (hv : v ∈ U) : -v ∈ U := by
    rw [hUd] at hv ⊢
    obtain ⟨w,hw,rfl⟩ := hv
    rw [← smul_neg]
    exact Set.smul_mem_smul_set (hkneg hw)
  have hzero : (0 : Ambient d) ∈ U := by
    obtain ⟨v,hv⟩ := K.2.2
    have h0 := K.1.convex.interior.midpoint_mem hv (hkneg hv)
    rw [midpoint_self_neg] at h0
    rw [hUd]
    simpa using Set.smul_mem_smul_set (a := (2:ℝ)) h0
  have hpair (i j : Fin n) (hij : i ≠ j) :
      Represents U 0 (fun ξ ↦ (a i * Real.cos (T i ξ)) * (a j * Real.cos (T j ξ))) := by
    let b := a i*a j/2
    have hplus : p i + p j ≠ 0 := fun h ↦ (hsep i j hij).2 (eq_neg_of_add_eq_zero_left h)
    have hminus := sub_ne_zero.mpr (hsep i j hij).1
    obtain ⟨hs,hd⟩ := hmix i j hij
    have H := represents_add (represents_cos hd (hneg hd) hminus (η i-η j) b)
      (represents_cos hs (hneg hs) hplus (η i+η j) b)
    convert H using 2
    · simp
    · rename_i ξ
      have hdv : inner ℝ (p i-p j) ξ + (η i-η j) = T i ξ - T j ξ := by
        simp [T,determinantPhase,inner_sub_left]; ring
      have hsv : inner ℝ (p i+p j) ξ + (η i+η j) = T i ξ + T j ξ := by
        simp [T,determinantPhase,inner_add_left]; ring
      rw [hdv,hsv]
      linear_combination (a i * a j/2) * Real.two_mul_cos_mul_cos (T i ξ) (T j ξ)
  have hoff := represents_sum_zero Finset.univ U
    (fun i ξ ↦ ∑ j ∈ Finset.univ.erase i, (a i * Real.cos (T i ξ))*(a j * Real.cos (T j ξ)))
    (fun i _ ↦ represents_sum_zero _ U _ (fun j hj ↦ hpair i j (Finset.ne_of_mem_erase hj).symm))
  let v := (2:ℝ) • (p i₀ - p i₁)
  have hv : v ∈ U := hUd ▸ Set.smul_mem_smul_set hshort
  have hvn : v ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr (hsep i₀ i₁ hne).1)
  have hsine : Represents U (γ/2) (fun ξ ↦ γ * (Real.sin (T i₀ ξ-T i₁ ξ))^2) := by
    have H := represents_add (represents_const hzero (γ/2))
      (represents_cos hv (hneg hv) hvn (2*(η i₀-η i₁)) (-γ/2))
    convert H using 2
    · simp
    · rename_i ξ
      have hs : inner ℝ v ξ + 2*(η i₀-η i₁) = 2*(T i₀ ξ-T i₁ ξ) := by
        simp [v,inner_smul_left,inner_sub_left,T,determinantPhase]; ring
      rw [hs,Real.sin_sq_eq_half_sub]
      ring
  obtain ⟨q, hs, hq, he⟩ := represents_add hoff hsine
  refine ⟨q, fun v hv ↦ by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv) (hs v h), ?_, ?_, ?_⟩
  · rw [hq]; congr 1; dsimp [γ]; ring
  · rw [hq]; simp only [zero_add,Complex.ofReal_re]
    exact div_pos (div_pos (lt_min (sq_pos_of_ne_zero ha₀) (sq_pos_of_ne_zero ha₁)) (by norm_num)) (by norm_num)
  · intro ξ
    exact (he ξ).symm
end TuranConvex
