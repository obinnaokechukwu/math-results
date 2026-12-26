module
public import SharpSparseBases.AlgorithmCandidateUnion
public import SharpSparseBases.AlgorithmSampleSound
import Mathlib.Tactic

/-! # Actual finite source union controller with real-valued proof budget.
The controller itself uses only actual rational ratios; real prices are
proof bounds, never used to compute choices. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def trialBudgetReal (rate:ℕ→ℝ) : ℕ→ℝ
  | 0=>0
  | n+1=>trialBudgetReal rate n+rate (n+1)

theorem trialBudgetReal_step (rate:ℕ→ℝ) (hm:Antitone rate) (a j:ℕ) :
    trialBudgetReal rate a+(j:ℝ)*rate (a+j)≤trialBudgetReal rate (a+j) := by
  induction j with
  | zero=>simp
  | succ j ih=>
    have hle:rate (a+j+1)≤rate (a+j):=hm (by omega)
    have h:=mul_le_mul_of_nonneg_left hle (show 0≤(j:ℝ) by positivity)
    change trialBudgetReal rate a+((j+1:ℕ):ℝ)*rate (a+j+1)≤trialBudgetReal rate (a+j)+rate (a+j+1)
    push_cast
    rw [add_mul,one_mul]
    linarith

theorem trialLoop_real_cost {A Box:Type} [DecidableEq A]
    (generate:Finset A→List (Trial A Box)) (rate:ℕ→ℝ) (hm:Antitone rate)
    (hg:∀ r:Finset A,r.Nonempty→∃ t∈generate r,0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤rate r.card)
    (n:ℕ) (r:Finset A) (hn:r.card≤n) :
    ∃ ts,trialLoop generate n r=some ts ∧
      ((ts.map Trial.cost).sum:ℝ)≤trialBudgetReal rate r.card := by
  classical
  induction n generalizing r with
  | zero=>
    have hr:r=∅:=Finset.card_eq_zero.mp (by omega)
    subst r
    simp [trialLoop,trialBudgetReal]
  | succ n ih=>
    by_cases hr:r=∅
    · subst r; simp [trialLoop,trialBudgetReal]
    · obtain ⟨q,hq,hqPos,hqr⟩:=hg r (Finset.ne_empty_iff_nonempty.mp hr)
      obtain ⟨t,ht,_,hpos,hbest⟩:=bestTrial_correct r (generate r) ⟨q,hq,hqPos⟩
      have hrate : (ratio r t:ℝ)≤rate r.card := (Rat.cast_mono (K:=ℝ) (hbest q hq hqPos)).trans hqr
      have hpc : 0<((newlyServed r t).card:ℝ) := by exact_mod_cast hpos
      unfold ratio at hrate
      push_cast at hrate
      have hcost := (div_le_iff₀ hpc).mp hrate
      change (t.cost:ℝ)≤rate r.card*((r∩t.marks).card:ℝ) at hcost
      have hh:=Finset.card_sdiff_add_card_inter r t.marks
      change 0<(r∩t.marks).card at hpos
      obtain ⟨ts,hTS,hbudget⟩:=ih (r\t.marks) (by omega)
      refine ⟨t::ts,by simp [trialLoop,hr,ht,hTS],?_⟩
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      have hstep:=trialBudgetReal_step rate hm (r\t.marks).card (r∩t.marks).card
      rw [hh] at hstep
      linarith

theorem trialLoop_selected {A Box:Type} [DecidableEq A]
    (generate:Finset A→List (Trial A Box))
    (hg:∀ r:Finset A,r.Nonempty→∃ t∈generate r,0<(newlyServed r t).card)
    (n:ℕ) (r:Finset A) (ts:List (Trial A Box)) (ht:trialLoop generate n r=some ts) :
    ∀ t∈ts,∃ s⊆r,t∈generate s := by
  induction n generalizing r ts with
  | zero=>
    simp only [trialLoop] at ht
    split at ht
    · simp_all
    · simp at ht
  | succ n ih=>
    simp only [trialLoop] at ht
    split at ht
    · simp_all
    · rename_i hr
      obtain ⟨t,hbest,hmem,hpos,_⟩:=bestTrial_correct r (generate r) (hg r (Finset.ne_empty_iff_nonempty.mp hr))
      rw [hbest] at ht
      cases hrec:trialLoop generate n (r\t.marks) with
      | none=>simp [hrec] at ht
      | some qs=>
        simp [hrec] at ht
        subst ts
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact ⟨r,Finset.Subset.refl _,hmem⟩
        · obtain ⟨s,hs,hmem⟩:=ih _ _ hrec q hq
          exact ⟨s,hs.trans Finset.sdiff_subset,hmem⟩

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

def emptyGridBox : GridBox R N Z := ⟨∅,fun _=>∅,∅⟩

def unionGridBox (A B:GridBox R N Z) : GridBox R N Z :=
  ⟨A.rows∪B.rows,fun i=>A.middle i∪B.middle i,A.last∪B.last⟩

def unionTrialBoxes : List (Trial (Fin C) (GridBox R N Z))→GridBox R N Z
  | []=>emptyGridBox
  | t::ts=>unionGridBox t.box (unionTrialBoxes ts)

theorem unionGridBox_cost (A B:GridBox R N Z) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hm:∀i,0≤costMid i) (hl:0≤costLast) :
    gridBoxCost costMid costLast (unionGridBox A B)≤gridBoxCost costMid costLast A+gridBoxCost costMid costLast B := by
  have hr : ((A.rows∪B.rows).card:ℚ)≤A.rows.card+B.rows.card := by exact_mod_cast Finset.card_union_le A.rows B.rows
  have hy : ((A.last∪B.last).card:ℚ)≤A.last.card+B.last.card := by exact_mod_cast Finset.card_union_le A.last B.last
  have hz : (∑ i,costMid i*((A.middle i∪B.middle i).card:ℚ))≤
      ∑ i,costMid i*((A.middle i).card+(B.middle i).card) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_union_le (A.middle i) (B.middle i)) (hm i)
  simp only [gridBoxCost,unionGridBox]
  simp only [mul_add,Finset.sum_add_distrib] at hz
  have hy' := mul_le_mul_of_nonneg_left hy hl
  rw [mul_add] at hy'
  linarith only [hr,hz,hy']

theorem unionTrialBoxes_cost (ts:List (Trial (Fin C) (GridBox R N Z)))
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm:∀i,0≤costMid i) (hl:0≤costLast)
    (ht:∀t∈ts,t.cost=gridBoxCost costMid costLast t.box) :
    gridBoxCost costMid costLast (unionTrialBoxes ts)≤(ts.map Trial.cost).sum := by
  induction ts with
  | nil=>simp [unionTrialBoxes,emptyGridBox,gridBoxCost]
  | cons t ts ih=>
    simp only [unionTrialBoxes,List.map_cons,List.sum_cons]
    exact (unionGridBox_cost t.box _ costMid costLast hm hl).trans
      (add_le_add (ht t (by simp)).ge (ih fun q hq=>ht q (by simp [hq])))

theorem unionTrialBoxes_covers (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (ts:List (Trial (Fin C) (GridBox R N Z))) (t:Trial (Fin C) (GridBox R N Z))
    (ht:t∈ts) (a:Fin C) (ha:boxCovers E t.box a) : boxCovers E (unionTrialBoxes ts) a := by
  induction ts with
  | nil=> simp at ht
  | cons q ts ih=>
    simp only [unionTrialBoxes]
    rcases List.mem_cons.mp ht with rfl|ht
    · obtain ⟨x,hx,z,hz,y,hy,he⟩:=ha
      exact ⟨x,Finset.mem_union_left _ hx,z,fun i=>Finset.mem_union_left _ (hz i),y,Finset.mem_union_left _ hy,he⟩
    · obtain ⟨x,hx,z,hz,y,hy,he⟩:=ih ht
      exact ⟨x,Finset.mem_union_right _ hx,z,fun i=>Finset.mem_union_right _ (hz i),y,Finset.mem_union_right _ hy,he⟩

end SharpSparseBases.Algorithm
