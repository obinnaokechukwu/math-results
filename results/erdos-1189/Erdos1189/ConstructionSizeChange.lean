module
public import Erdos1189.ConstructionRoster
public import Mathlib.Order.Interval.Finset.Fin
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}

noncomputable def increaseType (w:ConstructionType large u x→ℕ)
    (A:ConstructionType large u x) : ConstructionType large u x→ℕ :=
  Function.update w A (w A+1)

omit [Fintype I] in
theorem increaseType_value (w:ConstructionType large u x→ℕ)
    (A B:ConstructionType large u x) :
    increaseType w A B=w B+(if B=A then 1 else 0) := by
  classical
  by_cases he:B=A
  · subst B; simp [increaseType]
  · simp [increaseType,he]

theorem constructionWstar_sum (w:ConstructionType large u x→ℕ) (j:Fin b) :
    constructionWstar w j=∑ A:{A:ConstructionType large u x // constructionLast A=j},w A.val := by
  unfold constructionWstar ConstructionLabel
  simp

theorem constructionWstar_increase (w:ConstructionType large u x→ℕ)
    (A:ConstructionType large u x) (j:Fin b) :
    constructionWstar (increaseType w A) j=
      constructionWstar w j+(if constructionLast A=j then 1 else 0) := by
  classical
  rw [constructionWstar_sum,constructionWstar_sum]
  simp_rw [increaseType_value]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases he:constructionLast A=j
  · rw [ite_eq_left he]
    let a:{A:ConstructionType large u x // constructionLast A=j}:=⟨A,he⟩
    rw [Finset.sum_eq_single a]
    · simp [a]
    · intro B _ hB
      exact ite_eq_right (fun e=>hB (Subtype.ext e))
    · simp
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro B _
    exact ite_eq_right (fun e=>he (by rw [←e]; exact B.property))

theorem constructionPatternCard (w:ConstructionType large u x→ℕ) :
    Fintype.card (ConstructionPattern Q w)=
      ∑ A:ConstructionType large u x,Fintype.card (ConstructionTuple Q A)*w A := by
  unfold ConstructionPattern
  simp

/-- Increasing a type's multiplier multiplicity creates exactly
one new row per actual tuple of that type. -/
theorem constructionPattern_increase (w:ConstructionType large u x→ℕ)
    (A:ConstructionType large u x) :
    Fintype.card (ConstructionPattern Q (increaseType w A))=
      Fintype.card (ConstructionPattern Q w)+Fintype.card (ConstructionTuple Q A) := by
  classical
  rw [constructionPatternCard,constructionPatternCard]
  simp_rw [increaseType_value,Nat.mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single A]
  · simp
  · intro B _ hB
    simp [hB]
  · simp

/-- Literal size of the switch-prime block of the actual table. -/
noncomputable def switchPrimeCount (large:Fin b ↪ I) (Q:I→Type*)
    [∀ a,Fintype (Q a)] (D:ℕ) (W:Fin b→ℕ) : ℕ :=
  ∑ i:Fin b,∑ j:{j:Fin b // j≤i},Fintype.card (Q (large j.val)) *
    (D-W j.val-(if j.val<i then 1 else 0))

omit [Fintype I] [DecidableEq I] in
theorem switchPrime_card (D:ℕ) (W:Fin b→ℕ) :
    Fintype.card (Σ i:Fin b,Σ j:{j:Fin b // j≤i},Σ _q:Q (large j.val),
      Fin (D-W j.val-(if j.val<i then 1 else 0))) =
      switchPrimeCount large Q D W := by
  unfold switchPrimeCount
  simp

/-- Under the actual spare-switch condition, precisely n_j rows
are lost in every switch with i≥j. There is no monotonicity
assumption on the *total* construction size. -/
theorem switchPrime_decrease (w:ConstructionType large u x→ℕ)
    (A:ConstructionType large u x) (D:ℕ)
    (hCap:∀ j,constructionWstar (increaseType w A) j+1≤D) :
    switchPrimeCount large Q D (constructionWstar w)=
      switchPrimeCount large Q D (constructionWstar (increaseType w A))+
        (b-(constructionLast A).val)*Fintype.card (Q (large (constructionLast A))) := by
  classical
  let j0:=constructionLast A
  let loss (i:Fin b) (j:{j:Fin b // j≤i}):ℕ:=
    if j.val=j0 then Fintype.card (Q (large j0)) else 0
  have hrow (i:Fin b) (j:{j:Fin b // j≤i}) :
      Fintype.card (Q (large j.val)) *
          (D-constructionWstar w j.val-(if j.val<i then 1 else 0)) =
      Fintype.card (Q (large j.val)) *
          (D-constructionWstar (increaseType w A) j.val-(if j.val<i then 1 else 0))+
      loss i j := by
    have hinc:=constructionWstar_increase w A j.val
    have hcap:=hCap j.val
    by_cases hj:j.val=j0
    · have he:constructionLast A=j.val:=hj.symm
      simp only [he,ite_true] at hinc
      have hsub : D-constructionWstar w j.val-(if j.val<i then 1 else 0) =
          (D-constructionWstar (increaseType w A) j.val-(if j.val<i then 1 else 0))+1 := by
        split_ifs <;> omega
      rw [hsub,Nat.mul_add]
      simp [loss,hj]
    · have he:constructionLast A≠j.val:=fun e=>hj e.symm
      simp only [he,ite_false,add_zero] at hinc
      rw [hinc]
      simp [loss,hj]
  have hsum : switchPrimeCount large Q D (constructionWstar w)=
      switchPrimeCount large Q D (constructionWstar (increaseType w A))+
        ∑ i:Fin b,∑ j:{j:Fin b // j≤i},loss i j := by
    unfold switchPrimeCount
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _=>hrow i j)
  rw [hsum]
  congr 1
  have hloss (i:Fin b) : (∑ j:{j:Fin b // j≤i},loss i j)=
      if j0≤i then Fintype.card (Q (large j0)) else 0 := by
    by_cases hi:j0≤i
    · rw [ite_eq_left hi]
      let j:{j:Fin b // j≤i}:=⟨j0,hi⟩
      rw [Finset.sum_eq_single j]
      · simp [loss,j]
      · intro k _ hk
        exact ite_eq_right (fun e=>hk (Subtype.ext e))
      · simp
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro k _
      exact ite_eq_right (fun e=>hi (by rw [←e]; exact k.property))
  simp_rw [hloss]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hSet:(Finset.univ.filter (fun i:Fin b=>j0≤i))=Finset.Ici j0:=by ext i;simp
  rw [hSet,Fin.card_Ici]
  rfl

/-- Exact full row-count increment for the original labelled physical
construction, including all five control blocks. Its sign may be
negative. This is equation (increment) in the manuscript. -/
theorem construction_size_increment (w:ConstructionType large u x→ℕ)
    (A:ConstructionType large u x) (root:ℕ) (s:I→Fin h→ℕ)
    (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ) (c:∀ a,Q a→Fin h→ℕ)
    (hCap:∀ j,constructionWstar (increaseType w A) j+1≤D) :
    (Fintype.card (ConstructionRow (increaseType w A) root s t l D c
      (constructionWstar (increaseType w A))):ℤ) -
    (Fintype.card (ConstructionRow w root s t l D c (constructionWstar w)):ℤ) =
      (Fintype.card (ConstructionTuple Q A):ℤ) -
      ((b-(constructionLast A).val):ℕ)*(Fintype.card (Q (large (constructionLast A))):ℤ) := by
  have hp:=constructionPattern_increase (Q:=Q) w A
  have hs:=switchPrime_decrease (Q:=Q) w A D hCap
  unfold ConstructionRow ConstructionControl
  simp only [Fintype.card_sum]
  rw [switchPrime_card,switchPrime_card,hp,hs]
  push_cast
  ring

end Erdos1189
