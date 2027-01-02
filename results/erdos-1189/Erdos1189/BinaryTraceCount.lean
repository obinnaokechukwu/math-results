module
public import Erdos1189.TwoSurvivors
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

def binaryWord {p : ι→ℕ} (U : Finset ι) (d : Word p)
    (b : ∀ i,Bool→Fin (p i)) (z : U→Bool) : Word p :=
  fun i => if hi : i∈U then b i (z ⟨i,hi⟩) else d i

def ProjectionHits {p : ι→ℕ} (support : ρ→Finset ι) (a : ρ→Word p)
    (U : Finset ι) (r : ρ) (w : Word p) : Prop :=
  ∀ i∈support r,i∈U→w i=a r i

noncomputable def binaryHitSet {p : ι→ℕ} (support : ρ→Finset ι) (a : ρ→Word p)
    (U : Finset ι) (d : Word p) (b : ∀ i,Bool→Fin (p i)) (r : ρ) : Finset (U→Bool) := by
  classical
  exact Finset.univ.filter (fun z => ProjectionHits support a U r (binaryWord U d b z))

omit [DecidableEq ρ] in
theorem binary_hitSet_card {p : ι→ℕ} (support : ρ→Finset ι) (a : ρ→Word p)
    (U : Finset ι) (d : Word p) (b : ∀ i,Bool→Fin (p i)) (hb : ∀ i,Function.Injective (b i)) (r : ρ) :
    (binaryHitSet support a U d b r).card ≤ 2^(U.card-(U∩support r).card) := by
  classical
  let H := binaryHitSet support a U d b r
  let C := U\support r
  let f : H→(C→Bool) := fun z i => z.val ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
  have hf : Function.Injective f := by
    intro z z' he
    apply Subtype.ext
    funext i
    by_cases hi : i.val∈support r
    · have hz := (Finset.mem_filter.mp z.property).2 i.val hi i.property
      have hz' := (Finset.mem_filter.mp z'.property).2 i.val hi i.property
      have h1 : b i.val (z.val i)=a r i.val := by simpa [binaryWord,i.property] using hz
      have h2 : b i.val (z'.val i)=a r i.val := by simpa [binaryWord,i.property] using hz'
      exact hb _ (h1.trans h2.symm)
    · exact congrFun he ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hcard
  have hC : C.card=U.card-(U∩support r).card := by
    change (U\support r).card=U.card-(U∩support r).card
    rw [← Finset.sdiff_inter_self_left U (support r),Finset.card_sdiff_of_subset Finset.inter_subset_left]
  rw [hC] at hcard
  exact hcard

omit [DecidableEq ρ] in
/-- A collection of rows with trace length strictly larger than L cannot
cover the surviving binary choices when their number is at most 2^L. -/
theorem binary_long_escape {p : ι→ℕ} (support : ρ→Finset ι) (a : ρ→Word p)
    (U : Finset ι) (d : Word p) (b : ∀ i,Bool→Fin (p i)) (hb : ∀ i,Function.Injective (b i))
    (R : Finset ρ) (L : ℕ) (hR : R.card≤2^L)
    (hLong : ∀ r∈R,L<(U∩support r).card) :
    ∃ z : U→Bool, ∀ r∈R, ¬ProjectionHits support a U r (binaryWord U d b z) := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨r,hr⟩ := hne
    have hU : L+1≤U.card := by
      have h1 := hLong r hr
      have h2 := Finset.card_le_card (Finset.inter_subset_left : U∩support r⊆U)
      omega
    let H := R.biUnion (binaryHitSet support a U d b)
    have hBound : ∀ r∈R,(binaryHitSet support a U d b r).card≤2^(U.card-(L+1)) := by
      intro r hr
      have hh := binary_hitSet_card support a U d b hb r
      exact hh.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by have := hLong r hr; omega))
    have hH : H.card≤R.card*2^(U.card-(L+1)) := Finset.card_biUnion_le_card_mul _ _ _ hBound
    have hmul := Nat.mul_le_mul_right (2^(U.card-(L+1))) hR
    have hPow : 2^L * 2^(U.card-(L+1)) * 2 = 2^U.card := by
      rw [← pow_add,← pow_succ]
      congr 1
      omega
    have hpos : 0 < (2:ℕ)^L * 2^(U.card-(L+1)) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hlt : H.card < (Finset.univ : Finset (U→Bool)).card := by
      simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      omega
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨z,fun r hr hh=>hz (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩)⟩
  · exact ⟨fun _=>false,fun r hr=>False.elim (hne ⟨r,hr⟩)⟩

end Erdos1189
