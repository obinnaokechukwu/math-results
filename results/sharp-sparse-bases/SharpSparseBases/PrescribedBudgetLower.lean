module
public import SharpSparseBases.PrescribedBudget
import Mathlib.Tactic

/-! # Exact prescribed-capacity probability bound -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
variable {d N : ℕ}

noncomputable def prescribedBoxes (q : ℕ) (t : Fin (d+1)→ℕ) :
    Finset (Box (fun _ : Fin (d+2)=>Fin N)) :=
  by classical exact Finset.univ.filter (fun B=>(B 0).card≤q ∧ ∀ i,(B i.succ).card≤t i)

/-- Actual tagged list count and visible fraction with fixed individual
capacities. No Latin hypothesis is needed for this lower bound. -/
theorem prescribed_budget_probability_bound (T : (Fin (d+2)→Fin N)→Fin N)
    (q m : ℕ) (t : Fin (d+1)→ℕ) (hN : 0<N) (hm : m≤N)
    (hK : q+(∑ i,t i)≤(d+2)*N) :
    let K := q+∑ i,t i
    uniformProbability (Fin N) m (fun S=>∃ B : Box (fun _ : Fin (d+2)=>Fin N),
      (B 0).card≤q ∧ (∀ i,(B i.succ).card≤t i) ∧ Covers T B S)≤
    (Real.exp 1*((d+2:ℕ):ℝ)*N/K)^K*((q:ℝ)*(∏ i,(t i:ℝ))/N)^m := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let K := q+∑ i,t i
  let C : Finset (Box (fun _ : Fin (d+2)=>Fin N)) := prescribedBoxes q t
  let b : ℝ := (q:ℝ)*∏ i,(t i:ℝ)
  have hO : ∀ B∈C,((outputs T B).card:ℝ)≤b := by
    intro B hB
    obtain ⟨h0,ht⟩ := (Finset.mem_filter.mp hB).2
    have hcard : (outputs T B).card≤∏ i,(B i).card := by
      exact Finset.card_image_le.trans_eq (card_boxTuples B)
    apply (show ((outputs T B).card:ℝ)≤∏ i,((B i).card:ℝ) by exact_mod_cast hcard).trans
    rw [Fin.prod_univ_succ]
    exact mul_le_mul (by exact_mod_cast h0) (Finset.prod_le_prod₀ (fun i _=>by positivity) (fun i _=>by exact_mod_cast ht i))
      (by positivity) (by positivity)
  have hU := uniformProbability_union_le C (outputs T) (by simpa using hm) (show 0≤b by unfold b; positivity) hO
  have hE : (fun S=>∃ B∈C,S⊆outputs T B) =
      (fun S=>∃ B : Box (fun _ : Fin (d+2)=>Fin N),(B 0).card≤q ∧
        (∀ i,(B i.succ).card≤t i) ∧ Covers T B S) := by
    funext S
    apply propext
    simp [C,prescribedBoxes,Covers,and_assoc]
  rw [hE] at hU
  let A := Σ _ : Fin (d+2),Fin N
  have hA : Fintype.card A=(d+2)*N := by simp [A,Fintype.card_sigma]
  have hsub : C.image taggedBox⊆smallLists A K := by
    intro B hB
    obtain ⟨B',hB',rfl⟩ := Finset.mem_image.mp hB
    apply mem_smallLists.mpr
    rw [card_taggedBox]
    unfold unitCost
    rw [Fin.sum_univ_succ]
    obtain ⟨h0,ht⟩ := (Finset.mem_filter.mp hB').2
    exact Nat.add_le_add h0 (Finset.sum_le_sum (fun i _=>ht i))
  have hc : C.card≤(smallLists A K).card := by
    rw [←Finset.card_image_of_injective C taggedBox_injective]
    exact Finset.card_le_card hsub
  have hcount := card_smallLists_le_exp A (hA.symm ▸ hK)
  rw [hA,Nat.cast_mul] at hcount
  have hC : (C.card:ℝ)≤(Real.exp 1*((d+2:ℕ):ℝ)*N/K)^K := by
    exact (by exact_mod_cast hc : (C.card:ℝ)≤(smallLists A K).card).trans (by
      convert hcount using 2; ring)
  simp only [Fintype.card_fin] at hU
  exact hU.trans (mul_le_mul_of_nonneg_right hC (by unfold b; positivity))

end SharpSparseBases
