module
public import Erdos1189.InactiveRootEscape
public import Erdos1189.ActualPatternMoment
import Mathlib.Tactic.Tauto

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The high-moment count N_J is exactly the cardinal of the
physical retained compatible pattern rows with that large part. -/
theorem actual_small_compatible_count {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (z:∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    (J:Finset (ConstructionPrime I Q)) :
    let T:=↥((retainedPatterns R).filter fun r=>patternLargePrimeSet r=J)
    matchingPatternCount (fun r:T=>patternSmallPrimeSet r.val)
      (fun r q=>a (.inl r.val) (.prime q.1 q.2)) z =
      (((smallCompatiblePatterns p R a z).filter (fun r=>patternLargePrimeSet r=J)).card:ℝ) := by
  let U:Finset (ConstructionPattern Q w):=
    (retainedPatterns R).filter (fun r=>patternLargePrimeSet r=J)
  let T:=↥U
  let P:ConstructionPattern Q w → Prop := fun r=>
    ∀ q∈patternSmallPrimeSet r,z q=a (.inl r) (.prime q.1 q.2)
  let V:=U.filter P
  have hV:V=(smallCompatiblePatterns p R a z).filter (fun r=>patternLargePrimeSet r=J) := by
    ext r
    have hEq:patternPrimeSet r∩allSmallPrimes large=patternSmallPrimeSet r := by
      ext q
      simp [allSmallPrimes,patternSmallPrimeSet]
    simp only [V,U,P,Finset.mem_filter,smallCompatiblePatterns,compatibleRows,hEq]
    tauto
  let B:Finset T:=Finset.univ.filter (fun r=>P r.val)
  have hB:B.image Subtype.val=V:=by
    ext r
    constructor
    · intro hr
      obtain ⟨r',hr',rfl⟩:=Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨r'.property,(Finset.mem_filter.mp hr').2⟩
    · intro hr
      obtain ⟨hU,hP⟩:=Finset.mem_filter.mp hr
      exact Finset.mem_image.mpr ⟨⟨r,hU⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩,rfl⟩
  have hc:B.card=V.card:=by
    rw [←hB,Finset.card_image_of_injOn Subtype.val_injective.injOn]
  change matchingPatternCount (fun r:T=>patternSmallPrimeSet r.val)
    (fun r q=>a (.inl r.val) (.prime q.1 q.2)) z=_
  unfold matchingPatternCount
  have hsum:(∑ r:T,if RowHits (fun r:T=>patternSmallPrimeSet r.val)
      (fun r q=>a (.inl r.val) (.prime q.1 q.2)) r z then (1:ℝ) else 0)=
        ∑ r∈B,(1:ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    have hiff:RowHits (fun r:T=>patternSmallPrimeSet r.val)
      (fun r q=>a (.inl r.val) (.prime q.1 q.2)) r z↔P r.val:=Iff.rfl
    by_cases h:P r.val
    · rw [ite_eq_left (hiff.mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun hh=>h (hiff.mp hh)),ite_eq_right h]
  rw [hsum,Finset.sum_const,nsmul_eq_mul,mul_one,hc,hV]

end Erdos1189
