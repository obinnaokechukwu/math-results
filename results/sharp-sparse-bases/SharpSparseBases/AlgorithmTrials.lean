module
public import SharpSparseBases.AlgorithmGreedy
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Actual least-cost trial selection and removal of covered requests
The candidates contain literal cover data and covered symbols. Their
generation is separate from this finite selection and removal loop. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

structure Trial (A : Type) (Box : Type) where
  box : Box
  marks : Finset A
  cost : ℚ

def newlyServed {A Box : Type} [DecidableEq A] (r : Finset A) (t : Trial A Box) : Finset A :=
  r ∩ t.marks

def ratio {A Box : Type} [DecidableEq A] (r : Finset A) (t : Trial A Box) : ℚ :=
  t.cost/(newlyServed r t).card

def bestTrial {A Box : Type} [DecidableEq A] (r : Finset A)
    (ts : List (Trial A Box)) : Option (Trial A Box) :=
  argmax (fun t=>-ratio r t) (ts.filter fun t=>decide (0<(newlyServed r t).card))

theorem bestTrial_correct {A Box : Type} [DecidableEq A] (r : Finset A)
    (ts : List (Trial A Box)) (h : ∃ t∈ts,0<(newlyServed r t).card) :
    ∃ t, bestTrial r ts=some t ∧ t∈ts ∧ 0<(newlyServed r t).card ∧
      ∀ q∈ts,0<(newlyServed r q).card → ratio r t≤ratio r q := by
  obtain ⟨q,hq,hp⟩:=h
  have hn : ts.filter (fun t=>decide (0<(newlyServed r t).card))≠[] := by
    intro he
    have hm : q∈ts.filter (fun t=>decide (0<(newlyServed r t).card)) := List.mem_filter.mpr ⟨hq,decide_eq_true hp⟩
    rw [he] at hm
    simp at hm
  obtain ⟨t,ht⟩ := argmax_some (fun t=>-ratio r t) hn
  obtain ⟨hm,hmax⟩ := argmax_mem_max _ ht
  have hm' := List.mem_filter.mp hm
  refine ⟨t,ht,hm'.1,of_decide_eq_true hm'.2,?_⟩
  intro x hx hxp
  exact neg_le_neg_iff.mp (hmax x (List.mem_filter.mpr ⟨hx,decide_eq_true hxp⟩))

def trialLoop {A Box : Type} [DecidableEq A]
    (generate : Finset A→List (Trial A Box)) : ℕ→Finset A→Option (List (Trial A Box))
  | 0,r => if r=∅ then some [] else none
  | n+1,r => if r=∅ then some [] else
      match bestTrial r (generate r) with
      | none=>none
      | some t=>(trialLoop generate n (r\t.marks)).map (t::·)

theorem trialLoop_covers {A Box : Type} [DecidableEq A] (generate : Finset A→List (Trial A Box))
    (hg : ∀ r : Finset A,r.Nonempty→∃ t∈generate r,0<(newlyServed r t).card)
    (n : ℕ) (r : Finset A) (hn : r.card≤n) :
    ∃ ts,trialLoop generate n r=some ts ∧
      ts.length≤n ∧ ∀ a∈r,∃ t∈ts,a∈t.marks := by
  induction n generalizing r with
  | zero=>
    have hr : r=∅ := Finset.card_eq_zero.mp (by omega)
    subst r
    simp [trialLoop]
  | succ n ih=>
    by_cases hr : r=∅
    · subst r; simp [trialLoop]
    · obtain ⟨t,ht,_,hpos,_⟩:=bestTrial_correct r (generate r) (hg r (Finset.ne_empty_iff_nonempty.mp hr))
      have hh := Finset.card_sdiff_add_card_inter r t.marks
      change 0<(r∩t.marks).card at hpos
      obtain ⟨ts,hTS,hlen,hcov⟩:=ih (r\t.marks) (by omega)
      refine ⟨t::ts,?_,by simp;omega,?_⟩
      · simp [trialLoop,hr,ht,hTS]
      · intro a ha
        by_cases hm : a∈t.marks
        · exact ⟨t,by simp,hm⟩
        · obtain ⟨q,hq,hqa⟩:=hcov a (Finset.mem_sdiff.mpr ⟨ha,hm⟩)
          exact ⟨q,by simp [hq],hqa⟩

/-- A decreasing residual budget: each selected mark is charged its
own remaining-count index. -/
def trialBudget (rate : ℕ→ℚ) : ℕ→ℚ
  | 0=>0
  | n+1=>trialBudget rate n+rate (n+1)

theorem trialBudget_step (rate : ℕ→ℚ) (hm : Antitone rate) (a j : ℕ) :
    trialBudget rate a+(j:ℚ)*rate (a+j)≤trialBudget rate (a+j) := by
  induction j with
  | zero=>simp
  | succ j ih=>
    have hle : rate (a+j+1)≤rate (a+j) := hm (by omega)
    have h := mul_le_mul_of_nonneg_left hle (show 0≤(j:ℚ) by positivity)
    change trialBudget rate a+((j+1:ℕ):ℚ)*rate (a+j+1)≤
      trialBudget rate (a+j)+rate (a+j+1)
    push_cast
    rw [add_mul,one_mul]
    linarith

theorem trialLoop_cost {A Box : Type} [DecidableEq A]
    (generate : Finset A→List (Trial A Box)) (rate : ℕ→ℚ) (hm : Antitone rate)
    (hg : ∀ r : Finset A,r.Nonempty→∃ t∈generate r,
      0<(newlyServed r t).card ∧ ratio r t≤rate r.card)
    (n : ℕ) (r : Finset A) (hn : r.card≤n) :
    ∃ ts,trialLoop generate n r=some ts ∧
      (ts.map Trial.cost).sum≤trialBudget rate r.card := by
  induction n generalizing r with
  | zero=>
    have hr : r=∅ := Finset.card_eq_zero.mp (by omega)
    subst r
    simp [trialLoop,trialBudget]
  | succ n ih=>
    by_cases hr : r=∅
    · subst r; simp [trialLoop,trialBudget]
    · obtain ⟨q,hq,hqPos,hqr⟩:=hg r (Finset.ne_empty_iff_nonempty.mp hr)
      obtain ⟨t,ht,_,hpos,hbest⟩:=bestTrial_correct r (generate r) ⟨q,hq,hqPos⟩
      have hrate := (hbest q hq hqPos).trans hqr
      have hpc : 0<((newlyServed r t).card:ℚ) := by exact_mod_cast hpos
      have hcost := (div_le_iff₀ hpc).mp hrate
      change t.cost≤rate r.card*((r∩t.marks).card:ℚ) at hcost
      have hh := Finset.card_sdiff_add_card_inter r t.marks
      change 0<(r∩t.marks).card at hpos
      obtain ⟨ts,hTS,hbudget⟩:=ih (r\t.marks) (by omega)
      refine ⟨t::ts,by simp [trialLoop,hr,ht,hTS],?_⟩
      simp only [List.map_cons,List.sum_cons]
      have hstep := trialBudget_step rate hm (r\t.marks).card (r∩t.marks).card
      rw [hh] at hstep
      linarith

end SharpSparseBases.Algorithm
