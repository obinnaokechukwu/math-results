module
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Exact rational reciprocal sum, before passing to real asymptotics. -/
def reciprocalWeight (S : Finset ℕ) : ℚ := ∑ n ∈ S, (n:ℚ)⁻¹

theorem reciprocalWeight_nonneg (S : Finset ℕ) : 0 ≤ reciprocalWeight S := by
  exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)

theorem reciprocalWeight_mono {S T : Finset ℕ} (h : S ⊆ T) :
    reciprocalWeight S ≤ reciprocalWeight T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n)

theorem reciprocal_antitone {a b : ℕ} (ha : 0<a) (h : a≤b) : (b:ℚ)⁻¹≤(a:ℚ)⁻¹ :=
  (inv_le_inv₀ (Nat.cast_pos.mpr (ha.trans_le h)) (Nat.cast_pos.mpr ha)).mpr (Nat.cast_le.mpr h)

theorem reciprocalWeight_sdiff {A B : Finset ℕ} (h : B ⊆ A) :
    reciprocalWeight (A \ B) + reciprocalWeight B = reciprocalWeight A := by
  exact Finset.sum_sdiff h

/-- The genuine sorted prefix of a finite natural-number roster. -/
noncomputable def firstElements (D : Finset ℕ) (k : ℕ) (h : k≤D.card) : Finset ℕ :=
  Finset.univ.map (D.orderEmbOfCardLe h).toEmbedding

@[simp] theorem firstElements_card (D : Finset ℕ) (k : ℕ) (h : k≤D.card) :
    (firstElements D k h).card=k := by
  simp [firstElements]

theorem firstElements_subset (D : Finset ℕ) (k : ℕ) (h : k≤D.card) :
    firstElements D k h ⊆ D := by
  intro n hn
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hn
  exact D.orderEmbOfCardLe_mem h i

/-- Every prefix element is smaller than every omitted roster element. -/
theorem firstElements_before (D : Finset ℕ) (k : ℕ) (h : k≤D.card) {x y : ℕ}
    (hx : x∈firstElements D k h) (hy : y∈D) (hyn : y∉firstElements D k h) : x<y := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
  let j := (D.orderIsoOfFin rfl).symm ⟨y,hy⟩
  have hj : D.orderEmbOfFin rfl j = y := by
    change (D.orderIsoOfFin rfl j).val=y
    exact congrArg Subtype.val ((D.orderIsoOfFin rfl).apply_symm_apply ⟨y,hy⟩)
  have hkj : k≤j.val := by
    by_contra hlt
    have hlt' : j.val<k := Nat.lt_of_not_ge hlt
    let i' : Fin k := ⟨j.val,hlt'⟩
    apply hyn
    refine Finset.mem_map.mpr ⟨i',Finset.mem_univ _,?_⟩
    change D.orderEmbOfFin rfl (Fin.castLE h i')=y
    have he : Fin.castLE h i'=j := Fin.ext rfl
    rw [he,hj]
  rw [←hj]
  change D.orderEmbOfFin rfl (Fin.castLE h i) < D.orderEmbOfFin rfl j
  exact (D.orderEmbOfFin rfl).strictMono (show Fin.castLE h i<j from i.isLt.trans_le hkj)

/-- Compare two complementary pieces of equal cardinality using a single
reciprocal threshold. This is a small standalone numeric comparison. -/
theorem reciprocalWeight_threshold (A B : Finset ℕ) (hcard : A.card=B.card) (v : ℚ)
    (hA : ∀ a∈A,(a:ℚ)⁻¹≤v) (hB : ∀ b∈B,v≤(b:ℚ)⁻¹) :
    reciprocalWeight A≤reciprocalWeight B := by
  calc
    reciprocalWeight A ≤ A.card • v := Finset.sum_le_card_nsmul _ _ _ hA
    _ = B.card • v := by rw [hcard]
    _ ≤ reciprocalWeight B := Finset.card_nsmul_le_sum _ _ _ hB

theorem sameCard_sdiff_card (A B : Finset ℕ) (h : A.card=B.card) :
    (A \ B).card=(B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h2
  omega

theorem reciprocalWeight_sdiff_comparison (A B : Finset ℕ) (hcard : A.card=B.card)
    (hpos : ∀ n∈B,0<n) (hBefore : ∀ b∈B,∀ a∈A,b≤a) :
    reciprocalWeight A≤reciprocalWeight B := by
  by_cases he : B=∅
  · have he' : A=∅ := Finset.card_eq_zero.mp (hcard.trans (by simp [he]))
    rw [he,he']
  · have hn : B.Nonempty := Finset.ne_empty_iff_nonempty.mp he
    let b := B.max' hn
    have hb : b∈B := Finset.max'_mem _ _
    have hbpos : 0<b := hpos b hb
    apply reciprocalWeight_threshold A B hcard ((b:ℚ)⁻¹)
    · intro a ha
      exact reciprocal_antitone hbpos (hBefore b hb a ha)
    · intro z hz
      exact reciprocal_antitone (hpos z hz) (Finset.le_max' _ _ hz)

end Erdos1189
