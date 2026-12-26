module
public import SharpSparseBases.WitnessGreedy
import all SharpSparseBases.WitnessGreedy
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Uniform finite draws and literal prescribed coordinates -/
@[expose] public section
namespace SharpSparseBases
universe u v w

/-- Probability of an actual event on a uniform finite sample. -/
noncomputable def uniformProb {Ω : Type u} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  by classical exact uniformMean (fun ω => if P ω then 1 else 0)

theorem uniformProb_eq_card {Ω : Type u} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = (Fintype.card {ω // P ω} : ℝ) / Fintype.card Ω := by
  classical
  unfold uniformProb uniformMean
  congr 1
  have hh : (∑ ω : Ω, if P ω then (1:ℝ) else 0) = (Fintype.card {ω // P ω} : ℝ) := by
    rw [← Finset.sum_filter,Fintype.card_subtype]
    simp
  exact (Finset.sum_congr rfl (fun a _ => by by_cases h : P a <;> simp [h])).trans hh

theorem uniformMean_sum {Ω : Type u} {I : Type v} [Fintype Ω] [Fintype I]
    (f : Ω → I → ℝ) :
    uniformMean (fun ω => ∑ i, f ω i) = ∑ i, uniformMean (fun ω => f ω i) := by
  unfold uniformMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem uniformMean_const {Ω : Type u} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    uniformMean (fun _ : Ω => c) = c := by
  unfold uniformMean
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h, mul_div_cancel_left₀]

theorem uniformMean_mono {Ω : Type u} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : uniformMean f ≤ uniformMean g := by
  unfold uniformMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

/-- Assigning fixed values on specified positions leaves a genuine free function
on the complement, independently of the values assigned. -/
noncomputable def fixedDrawEquiv {I : Type u} {B : Type v} [DecidableEq I]
    (T : Finset I) (v : {i // i ∈ T} → B) :
    {f : I → B // ∀ i : {i // i ∈ T}, f i.val = v i} ≃ ({i // i ∉ T} → B) where
  toFun f i := f.val i.val
  invFun g := ⟨fun i => if hi : i ∈ T then v ⟨i,hi⟩ else g ⟨i,hi⟩, by intro i; simp [i.property]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · simpa [hi] using (f.property ⟨i,hi⟩).symm
    · simp [hi]
  right_inv g := by
    funext i
    simp [i.property]

/-- Exact count for an independent list with any prescribed distinct slots. -/
theorem fixedDraw_card {I : Type u} {B : Type v} [Fintype I] [Fintype B] [DecidableEq B] [DecidableEq I]
    (T : Finset I) (v : {i // i ∈ T} → B) :
    Fintype.card {f : I → B // ∀ i : {i // i ∈ T}, f i.val = v i} =
      Fintype.card B ^ (Fintype.card I - T.card) := by
  classical
  rw [Fintype.card_congr (fixedDrawEquiv T v),Fintype.card_fun]
  simp

/-- The actual probability of k prescribed distinct slots is N^{-k}. -/
theorem fixedDraw_prob {I : Type u} {B : Type v} [Fintype I] [Fintype B]
    [Nonempty B] [DecidableEq B] [DecidableEq I]
    (T : Finset I) (v : {i // i ∈ T} → B) :
    uniformProb (fun (f : I → B) => ∀ i : {i // i ∈ T}, f i.val = v i) =
      1 / (Fintype.card B : ℝ)^T.card := by
  classical
  rw [uniformProb_eq_card,fixedDraw_card,Fintype.card_fun]
  push_cast
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : Fintype.card I - T.card + T.card = Fintype.card I := Nat.sub_add_cancel (Finset.card_le_univ T)
  rw [← hcard,pow_add]
  rw [mul_comm]
  field_simp [hB]
  simp

/-- Uniform product conditioning by actual finite fibres. -/
theorem uniformMean_prod {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ]
    (f : Ω × Λ → ℝ) :
    uniformMean f = uniformMean (fun ω => uniformMean (fun l => f (ω,l))) := by
  classical
  unfold uniformMean
  rw [←Finset.univ_product_univ,Finset.sum_product,Fintype.card_prod,Nat.cast_mul]
  simp only [← Finset.sum_div]
  rw [div_div,mul_comm]

theorem uniformProb_prod {Ω : Type u} {Λ : Type v} [Fintype Ω] [Fintype Λ]
    (P : Ω×Λ → Prop) :
    uniformProb P = uniformMean (fun ω => uniformProb (fun l => P (ω,l))) :=
  uniformMean_prod _

end SharpSparseBases
