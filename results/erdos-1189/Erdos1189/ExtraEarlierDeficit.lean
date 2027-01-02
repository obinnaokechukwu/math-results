module
public import Erdos1189.TestSlotsProbability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- A normalized conditional extra symbol preserves all old event
masses after summing it out, even if its alphabet depends on the
original small history. -/
theorem conditional_extra_event {Z D:Type*} [Fintype Z] [Fintype D]
    (m:Z → ℝ) (d:Z → D → ℝ) (P:Z → Prop) (hd:∀ z,∑ a:D,d z a=1) :
    (∑ z:Z×D,if P z.1 then m z.1*d z.1 z.2 else 0)=
      ∑ z:Z,if P z then m z else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h:P z
  · simp only [h,ite_true,←Finset.mul_sum,hd z,mul_one]
  · simp [h]

/-- Matching a particular earlier symbol from at least two available
alternatives costs at most half, conditionally on each original
history. This remains true after summing over those histories. -/
theorem conditional_extra_target_half {Z D:Type*} [Fintype Z] [Fintype D]
    (m:Z → ℝ) (d:Z → D → ℝ) (P:Z → Prop) (target:D)
    (hm:∀ z,0≤m z) (hh:∀ z,d z target≤1/2) :
    (∑ z:Z×D,if P z.1 ∧ z.2=target then m z.1*d z.1 z.2 else 0)≤
      (1/2)*(∑ z:Z,if P z then m z else 0) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz:P z
  · simp only [hz,true_and,ite_true]
    rw [Finset.sum_eq_single target]
    · rw [ite_eq_left (show target=target from rfl)]
      exact (mul_le_mul_of_nonneg_left (hh z) (hm z)).trans_eq (mul_comm _ _)
    · intro a _ ha
      simp [ha]
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  · simp [hz]

/-- The exact earlier-surplus contradiction, on the original candidate
roster. An appended conditional symbol of mass at most one half at
the target pair-label symbol preserves all ordinary cap estimates,
while halves that particular row. If the pointwise full-hit argument
still covers every positive good draw, the total allowance cannot
cover. -/
theorem earlier_extra_deficit_impossible {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (i:Fin b) (hQ:∀ j,0<Fintype.card (Q j))
    (X:ℝ) (hX:2≤X) (a:ℕ) (ha:0<a) (hax:(a:ℝ)≤X) (hW:constructionWstar w i≤a)
    (hnx:∀ r:TestCandidate (Q:=Q) w i,(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)≤X)
    {Z D:Type*} [Fintype Z] [Fintype D]
    (m:Z → ℝ) (d:Z → D → ℝ) (hm:∀ z,0≤m z) (ht:∑ z,m z=1)
    (hd:∀ z,∀ a,0≤d z a) (hdt:∀ z,∑ a,d z a=1)
    (bad:Z → Prop) (hit:TestCandidate (Q:=Q) w i → Z → Prop)
    (target:TestCandidate (Q:=Q) w i) (symbol:D) (hh:∀ z,d z symbol≤1/2)
    (hbad:(∑ z:Z,if bad z then m z else 0)≤X⁻¹^4)
    (hcap:∀ r,(∑ z:Z,if hit r z then m z else 0)≤
      1/((a:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)))
    (hcover:∀ z:Z×D,0<m z.1*d z.1 z.2 → ¬bad z.1 →
      ∃ r,hit r z.1 ∧ (r=target → z.2=symbol)) :
    False := by
  let M:Z×D → ℝ:=fun z=>m z.1*d z.1 z.2
  let Hit:TestCandidate (Q:=Q) w i → Z×D → Prop:=
    fun r z=>hit r z.1 ∧ (r=target → z.2=symbol)
  have hMt:∑ z:Z×D,M z=1 := by
    rw [Fintype.sum_prod_type]
    unfold M
    simp only [←Finset.mul_sum,hdt,mul_one,ht]
  have hM (z:Z×D):0≤M z:=mul_nonneg (hm z.1) (hd z.1 z.2)
  have hMb:(∑ z:Z×D,if bad z.1 then M z else 0)≤X⁻¹^4:=
    (conditional_extra_event m d bad hdt).trans_le hbad
  have hhcap (r:TestCandidate (Q:=Q) w i):
      (∑ z:Z×D,@ite ℝ (Hit r z) (Classical.propDecidable (Hit r z)) (M z) 0)≤
        1/((a:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)) := by
    calc
      _ ≤ ∑ z:Z×D,if hit r z.1 then M z else 0 := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hr:Hit r z
        · rw [ite_eq_left hr,ite_eq_left hr.1]
        · rw [ite_eq_right hr]
          split
          · exact hM z
          · exact le_rfl
      _ = ∑ z:Z,if hit r z then m z else 0:=conditional_extra_event m d (hit r) hdt
      _ ≤ _ :=hcap r
  have hhhalf (r:TestCandidate (Q:=Q) w i) (hr:r=target):
      (∑ z:Z×D,@ite ℝ (Hit r z) (Classical.propDecidable (Hit r z)) (M z) 0)≤
        1/(2*(a:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) r.1.1.val):ℝ)) := by
    subst r
    unfold Hit
    simp only [true_implies]
    calc
      _ ≤ (1/2)*(∑ z:Z,if hit target z then m z else 0):=
        conditional_extra_target_half m d (hit target) symbol hm hh
      _ ≤ (1/2)*(1/((a:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) target.1.1.val):ℝ))):=
        mul_le_mul_of_nonneg_left (hcap target) (by norm_num)
      _ = _ := by ring
  obtain ⟨_,h⟩:=original_test_slots_forced w i hQ X hX a ha hax hW hnx M hM hMt
    (fun z=>bad z.1) Hit (fun r=>r=target) hMb hcover hhcap hhhalf
  exact h target rfl

end Erdos1189
